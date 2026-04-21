/**
 * CryptoRadar Backend v2
 * ─────────────────────
 * Runs 24/7 on Koyeb (free tier, no sleep).
 * Every 3 minutes: fetches Binance data, computes indicators,
 * saves predictions, evaluates 24h outcomes, tunes weights,
 * sends Telegram alerts.
 *
 * Storage: SQLite via better-sqlite3 (single file, zero config)
 * API:     Express REST — the frontend reads state from here
 */

import express from 'express';
import fetch from 'node-fetch';
import Database from 'better-sqlite3';
import cron from 'node-cron';
import { fileURLToPath } from 'url';
import { dirname, join } from 'path';

const __dirname = dirname(fileURLToPath(import.meta.url));
const app = express();
app.use(express.json());

// ── CORS: allow your Netlify frontend ───────────────────────────────────────
app.use((req, res, next) => {
  res.header('Access-Control-Allow-Origin', '*');
  res.header('Access-Control-Allow-Headers', 'Content-Type');
  res.header('Access-Control-Allow-Methods', 'GET,POST,PUT,DELETE,OPTIONS');
  if (req.method === 'OPTIONS') return res.sendStatus(200);
  next();
});

// ══════════════════════════════════════════════════════════════════════════════
// 1. DATABASE  (SQLite — single file, persists on Koyeb disk)
// ══════════════════════════════════════════════════════════════════════════════
const db = new Database(join(__dirname, 'cryptoradar.db'));

db.exec(`
  CREATE TABLE IF NOT EXISTS settings (
    key   TEXT PRIMARY KEY,
    value TEXT NOT NULL
  );

  CREATE TABLE IF NOT EXISTS weights (
    indicator TEXT PRIMARY KEY,
    value     REAL NOT NULL
  );

  CREATE TABLE IF NOT EXISTS predictions (
    id              INTEGER PRIMARY KEY AUTOINCREMENT,
    symbol          TEXT    NOT NULL,
    pair            TEXT    NOT NULL,
    timestamp       INTEGER NOT NULL,
    price_at_signal REAL    NOT NULL,
    score           INTEGER NOT NULL,
    alert           TEXT    NOT NULL,
    signals_fired   TEXT    NOT NULL,   -- JSON array
    outcome         TEXT    NOT NULL DEFAULT 'pending',
    price_after_24h REAL,
    pct_change_24h  REAL,
    notified        INTEGER NOT NULL DEFAULT 0
  );

  CREATE TABLE IF NOT EXISTS tuning_log (
    id         INTEGER PRIMARY KEY AUTOINCREMENT,
    timestamp  INTEGER NOT NULL,
    symbol     TEXT    NOT NULL,
    outcome    TEXT    NOT NULL,
    pct_change REAL    NOT NULL,
    changes    TEXT    NOT NULL    -- JSON array of {sig, from, to}
  );

  CREATE TABLE IF NOT EXISTS alert_cooldown (
    symbol      TEXT PRIMARY KEY,
    last_alerted INTEGER NOT NULL
  );

  CREATE INDEX IF NOT EXISTS idx_predictions_symbol    ON predictions(symbol);
  CREATE INDEX IF NOT EXISTS idx_predictions_outcome   ON predictions(outcome);
  CREATE INDEX IF NOT EXISTS idx_predictions_timestamp ON predictions(timestamp);
`);

// ── DB helpers ───────────────────────────────────────────────────────────────
const getSetting  = (key) => db.prepare('SELECT value FROM settings WHERE key=?').get(key)?.value;
const setSetting  = (key, val) => db.prepare('INSERT OR REPLACE INTO settings(key,value) VALUES(?,?)').run(key, String(val));
const getWeight   = (ind) => db.prepare('SELECT value FROM weights WHERE indicator=?').get(ind)?.value;
const setWeight   = (ind, val) => db.prepare('INSERT OR REPLACE INTO weights(indicator,value) VALUES(?,?)').run(ind, val);

// ── Default weights ──────────────────────────────────────────────────────────
const DEFAULT_WEIGHTS = { VOL:1.0, RSI:1.0, MACD:1.0, BB:1.0, MOM:1.0, OBV:1.0, TREND:1.2 };
const WEIGHT_MIN = 0.3, WEIGHT_MAX = 2.5;
const TUNE_SUCCESS = 0.05, TUNE_PARTIAL = 0.02, TUNE_FAIL = -0.03;
const SUCCESS_THRESHOLD = 30, PARTIAL_THRESHOLD = 5;

function loadWeights() {
  const w = { ...DEFAULT_WEIGHTS };
  for (const k of Object.keys(w)) {
    const v = getWeight(k);
    if (v !== undefined) w[k] = parseFloat(v);
  }
  return w;
}

function saveWeights(weights) {
  for (const [k, v] of Object.entries(weights)) setWeight(k, v);
}

// ══════════════════════════════════════════════════════════════════════════════
// 2. TECHNICAL INDICATORS
// ══════════════════════════════════════════════════════════════════════════════
function calcRSI(closes, period = 14) {
  if (closes.length < period + 1) return 50;
  const gains = [], losses = [];
  for (let i = 1; i < closes.length; i++) {
    const d = closes[i] - closes[i-1];
    gains.push(d > 0 ? d : 0);
    losses.push(d < 0 ? -d : 0);
  }
  let ag = gains.slice(0, period).reduce((a,b)=>a+b,0) / period;
  let al = losses.slice(0, period).reduce((a,b)=>a+b,0) / period;
  for (let i = period; i < gains.length; i++) {
    ag = (ag*(period-1)+gains[i]) / period;
    al = (al*(period-1)+losses[i]) / period;
  }
  if (al === 0) return 100;
  return 100 - (100/(1+ag/al));
}

function calcEMA(values, period) {
  const k = 2/(period+1);
  let ema = values.slice(0, period).reduce((a,b)=>a+b,0) / period;
  for (let i = period; i < values.length; i++) ema = values[i]*k + ema*(1-k);
  return ema;
}

function calcMACD(closes) {
  if (closes.length < 27) return { hist: 0, macd: 0 };
  const line = [];
  for (let i = 25; i < closes.length; i++)
    line.push(calcEMA(closes.slice(0,i+1),12) - calcEMA(closes.slice(0,i+1),26));
  const macd = line[line.length-1];
  const signal = line.length >= 9 ? calcEMA(line, 9) : macd;
  return { macd, signal, hist: macd - signal };
}

function calcBB(closes, period = 20) {
  if (closes.length < period) return { pct: 50, width: 0 };
  const slice = closes.slice(-period);
  const mid   = slice.reduce((a,b)=>a+b,0)/period;
  const std   = Math.sqrt(slice.map(v=>(v-mid)**2).reduce((a,b)=>a+b,0)/period);
  const upper = mid+2*std, lower = mid-2*std;
  const last  = closes[closes.length-1];
  const pct   = upper===lower ? 50 : ((last-lower)/(upper-lower))*100;
  return { pct, width: mid>0 ? ((upper-lower)/mid)*100 : 0 };
}

function calcOBV(klines) {
  if (!klines || klines.length < 2) return { slope: 0 };
  let obv = 0; const arr = [];
  for (let i = 1; i < klines.length; i++) {
    const c = parseFloat(klines[i][4]), p = parseFloat(klines[i-1][4]), v = parseFloat(klines[i][5]);
    obv += c > p ? v : c < p ? -v : 0;
    arr.push(obv);
  }
  if (arr.length < 10) return { slope: 0 };
  const r = arr.slice(-10);
  return { slope: r[0] !== 0 ? ((r[r.length-1]-r[0])/Math.abs(r[0]))*100 : 0 };
}

function calcMom(closes, period = 10) {
  if (closes.length < period+1) return 0;
  const p = closes[closes.length-1-period], c = closes[closes.length-1];
  return p > 0 ? ((c-p)/p)*100 : 0;
}

function calcVolRatio(klines) {
  if (!klines || klines.length < 5) return 1;
  const vols = klines.map(k=>parseFloat(k[5]));
  const avg  = vols.slice(0,-1).reduce((a,b)=>a+b,0)/(vols.length-1);
  return avg > 0 ? vols[vols.length-1]/avg : 1;
}

// ══════════════════════════════════════════════════════════════════════════════
// 3. SCORING ENGINE
// ══════════════════════════════════════════════════════════════════════════════
function computeScore(ind, symbol, trendingSet, weights) {
  const { rsi, macd, bb, mom, obvSlope, volRatio } = ind;
  const w = weights;
  const signals = [];
  let raw = 0;

  const add = (name, pts) => { signals.push(name); raw += pts * (w[name] || 1); };

  if (volRatio >= 3)        add('VOL', 2);
  else if (volRatio >= 1.8) add('VOL', 1);

  if (rsi < 35)        add('RSI', 2);
  else if (rsi < 45)   add('RSI', 1);

  if (macd.hist > 0 && Math.abs(macd.hist) < Math.abs(macd.macd||1)*0.3) add('MACD', 2);
  else if (macd.hist > 0) add('MACD', 1);

  if (bb.pct < 20)       add('BB', 2);
  else if (bb.pct < 35)  add('BB', 1);

  if (mom > 5 && mom < 25) add('MOM', 2);
  else if (mom > 2)        add('MOM', 1);

  if (obvSlope > 15)      add('OBV', 2);
  else if (obvSlope > 5)  add('OBV', 1);

  if (trendingSet.has(symbol)) add('TREND', 2);

  const score = Math.min(Math.round(raw), 10);
  const alert = score >= 7 ? 'hot' : score >= 5 ? 'warm' : score >= 3 ? 'watch' : 'neutral';
  return { score, signals, alert };
}

// ══════════════════════════════════════════════════════════════════════════════
// 4. TELEGRAM
// ══════════════════════════════════════════════════════════════════════════════
async function sendTelegram(token, chatId, text) {
  try {
    const res = await fetch(`https://api.telegram.org/bot${token}/sendMessage`, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ chat_id: chatId, text, parse_mode: 'HTML' })
    });
    const j = await res.json();
    if (!j.ok) log(`Telegram error: ${j.description}`);
    return j.ok;
  } catch(e) {
    log(`Telegram fetch failed: ${e.message}`);
    return false;
  }
}

async function maybeSendAlert(coin, trendingSet) {
  const token    = getSetting('tg_token');
  const chatId   = getSetting('tg_chatid');
  const minScore = parseInt(getSetting('tg_minscore') || '7');
  const cooldown = parseInt(getSetting('tg_cooldown') || '120') * 60 * 1000;

  if (!token || !chatId) return;
  if (coin.score < minScore) return;

  // Cooldown check
  const last = db.prepare('SELECT last_alerted FROM alert_cooldown WHERE symbol=?').get(coin.symbol);
  if (last && (Date.now() - last.last_alerted) < cooldown) return;

  db.prepare('INSERT OR REPLACE INTO alert_cooldown(symbol,last_alerted) VALUES(?,?)').run(coin.symbol, Date.now());

  const change = coin.change >= 0 ? `+${coin.change.toFixed(2)}%` : `${coin.change.toFixed(2)}%`;
  const trendLine = trendingSet.has(coin.symbol) ? '\n🔥 Currently trending on CoinGecko!' : '';
  const msg = `🔥 <b>HOT Signal Detected!</b>\n\n🪙 <b>${coin.symbol}</b> (${coin.pair})\n💵 Price: $${coin.price.toFixed(coin.price < 1 ? 6 : 2)}\n📈 24h change: ${change}\n📊 Signal score: ${coin.score}/10\n🔔 Signals: ${coin.signals.join(', ')}${trendLine}\n\n⚠️ Always use a stop-loss. Not financial advice.`;
  await sendTelegram(token, chatId, msg);
}

// ══════════════════════════════════════════════════════════════════════════════
// 5. PREDICTION ENGINE
// ══════════════════════════════════════════════════════════════════════════════
function savePrediction(coin) {
  // Only one prediction per coin per 4h window
  const cutoff = Date.now() - 4*60*60*1000;
  const existing = db.prepare(
    'SELECT id FROM predictions WHERE symbol=? AND timestamp>? AND outcome=?'
  ).get(coin.symbol, cutoff, 'pending');
  if (existing) return;

  db.prepare(`
    INSERT INTO predictions(symbol,pair,timestamp,price_at_signal,score,alert,signals_fired,outcome)
    VALUES(?,?,?,?,?,?,?,'pending')
  `).run(coin.symbol, coin.pair, Date.now(), coin.price, coin.score, coin.alert, JSON.stringify(coin.signals));
}

function evaluatePredictions(currentPrices) {
  const EVAL_WINDOW = 24*60*60*1000;
  const pending = db.prepare("SELECT * FROM predictions WHERE outcome='pending'").all();
  const weights = loadWeights();

  for (const pred of pending) {
    const age = Date.now() - pred.timestamp;
    if (age < EVAL_WINDOW) continue;

    const priceNow = currentPrices[pred.symbol];
    if (!priceNow) continue;

    const pct = pred.price_at_signal > 0
      ? ((priceNow - pred.price_at_signal) / pred.price_at_signal) * 100
      : 0;

    const outcome = pct >= SUCCESS_THRESHOLD ? 'success'
                  : pct >= PARTIAL_THRESHOLD ? 'partial'
                  : 'fail';

    db.prepare(`
      UPDATE predictions SET outcome=?, price_after_24h=?, pct_change_24h=? WHERE id=?
    `).run(outcome, priceNow, pct, pred.id);

    // ── Auto-tune weights ────────────────────────────────────────────────────
    const delta  = outcome === 'success' ? TUNE_SUCCESS : outcome === 'partial' ? TUNE_PARTIAL : TUNE_FAIL;
    const sigs   = JSON.parse(pred.signals_fired || '[]');
    const changes = [];

    for (const sig of sigs) {
      if (!(sig in weights)) continue;
      const oldVal = weights[sig];
      const newVal = parseFloat(Math.max(WEIGHT_MIN, Math.min(WEIGHT_MAX, oldVal + delta)).toFixed(3));
      if (Math.abs(newVal - oldVal) > 0.001) {
        weights[sig] = newVal;
        changes.push({ sig, from: oldVal.toFixed(3), to: newVal.toFixed(3) });
      }
    }

    saveWeights(weights);

    db.prepare(`
      INSERT INTO tuning_log(timestamp,symbol,outcome,pct_change,changes)
      VALUES(?,?,?,?,?)
    `).run(Date.now(), pred.symbol, outcome, pct, JSON.stringify(changes));

    log(`[AutoTune] ${pred.symbol} → ${outcome} (${pct.toFixed(1)}%) | ${changes.map(c=>`${c.sig}:${c.from}→${c.to}`).join(', ') || 'no change'}`);

    // Notify about successful prediction via Telegram
    if (outcome === 'success') {
      const token  = getSetting('tg_token');
      const chatId = getSetting('tg_chatid');
      if (token && chatId) {
        const changesStr = changes.map(c=>`${c.sig}: ${c.from}→${c.to}`).join(', ');
        sendTelegram(token, chatId,
          `✅ <b>Prediction Confirmed!</b>\n\n🪙 ${pred.symbol}: <b>+${pct.toFixed(1)}%</b> in 24h\n📊 Signal score was: ${pred.score}/10\n🔔 Signals: ${pred.signals_fired}\n⚖ Weights updated: ${changesStr || 'none'}`
        );
      }
    }
  }
}

// ══════════════════════════════════════════════════════════════════════════════
// 6. MAIN SCAN LOOP
// ══════════════════════════════════════════════════════════════════════════════
const BINANCE   = 'https://data-api.binance.vision';
const COINGECKO = 'https://api.coingecko.com/api/v3';
let   lastScanResult = null;
let   scanRunning    = false;

function log(msg) {
  console.log(`[${new Date().toISOString()}] ${msg}`);
}

async function fetchKlines(symbol, interval='4h', limit=60) {
  try {
    const r = await fetch(`${BINANCE}/api/v3/klines?symbol=${symbol}&interval=${interval}&limit=${limit}`);
    if (!r.ok) return null;
    return r.json();
  } catch { return null; }
}

async function fetchTrending() {
  try {
    const r = await fetch(`${COINGECKO}/search/trending`);
    if (!r.ok) return new Set();
    const d = await r.json();
    return new Set((d.coins||[]).map(c=>(c.item?.symbol||'').toUpperCase()));
  } catch { return new Set(); }
}

async function runScan() {
  if (scanRunning) return;
  scanRunning = true;
  log('Starting scan…');

  try {
    const [tickerRes, trendingSet] = await Promise.all([
      fetch(`${BINANCE}/api/v3/ticker/24hr`).then(r=>r.json()),
      fetchTrending()
    ]);

    const usdtPairs = tickerRes
      .filter(t => t.symbol.endsWith('USDT') && parseFloat(t.quoteVolume) > 100000)
      .sort((a,b) => parseFloat(b.quoteVolume)-parseFloat(a.quoteVolume))
      .slice(0, 300);

    const weights = loadWeights();
    const coins   = [];
    const prices  = {};

    // Batch klines fetches — 10 at a time with 150ms pause
    const batchSize = 10;
    for (let i = 0; i < usdtPairs.length; i += batchSize) {
      const batch = usdtPairs.slice(i, i+batchSize);
      const results = await Promise.all(batch.map(async t => {
        const klines = await fetchKlines(t.symbol);
        return { t, klines };
      }));

      for (const { t, klines } of results) {
        const closes   = klines ? klines.map(k=>parseFloat(k[4])) : [];
        const symbol   = t.symbol.replace('USDT','');
        const price    = parseFloat(t.lastPrice);
        prices[symbol] = price;

        const ind = {
          rsi:      closes.length>=15 ? calcRSI(closes)   : 50,
          macd:     closes.length>=27 ? calcMACD(closes)  : { hist:0, macd:0 },
          bb:       closes.length>=20 ? calcBB(closes)    : { pct:50, width:0 },
          mom:      closes.length>=11 ? calcMom(closes)   : 0,
          obvSlope: calcOBV(klines).slope,
          volRatio: calcVolRatio(klines)
        };

        const { score, signals, alert } = computeScore(ind, symbol, trendingSet, weights);

        coins.push({
          symbol, pair: t.symbol, price,
          change: parseFloat(t.priceChangePercent),
          volume: parseFloat(t.quoteVolume),
          high:   parseFloat(t.highPrice),
          low:    parseFloat(t.lowPrice),
          score, signals, alert,
          isTrending: trendingSet.has(symbol),
          indicators: ind
        });
      }

      if (i+batchSize < usdtPairs.length) await new Promise(r=>setTimeout(r,150));
    }

    // Evaluate pending predictions with updated prices
    evaluatePredictions(prices);

    // Save predictions for notable coins & send alerts
    for (const coin of coins) {
      if (coin.score >= 3) savePrediction(coin);
      if (coin.alert === 'hot') await maybeSendAlert(coin, trendingSet);
    }

    // Cache result for API responses
    lastScanResult = {
      timestamp: Date.now(),
      count:     coins.length,
      hot:       coins.filter(c=>c.alert==='hot').length,
      coins:     coins.sort((a,b)=>b.score-a.score),
      trending:  [...trendingSet],
      weights:   loadWeights()
    };

    log(`Scan done — ${coins.length} pairs, ${coins.filter(c=>c.alert==='hot').length} HOT`);

  } catch(err) {
    log(`Scan error: ${err.message}`);
  }

  scanRunning = false;
}

// ══════════════════════════════════════════════════════════════════════════════
// 7. REST API  (read by the Netlify frontend)
// ══════════════════════════════════════════════════════════════════════════════

// Health check — keeps Koyeb awake, also used by UptimeRobot
app.get('/health', (req, res) => {
  res.json({ status:'ok', uptime: process.uptime(), ts: Date.now() });
});

// Latest scan results
app.get('/api/scan', (req, res) => {
  if (!lastScanResult) return res.json({ ready:false });
  res.json({ ready:true, ...lastScanResult });
});

// Prediction history
app.get('/api/predictions', (req, res) => {
  const limit  = Math.min(parseInt(req.query.limit||'200'), 500);
  const offset = parseInt(req.query.offset||'0');
  const rows   = db.prepare(`
    SELECT * FROM predictions ORDER BY timestamp DESC LIMIT ? OFFSET ?
  `).all(limit, offset);
  const total  = db.prepare('SELECT COUNT(*) as n FROM predictions').get().n;
  const stats  = db.prepare(`
    SELECT
      COUNT(*) as total,
      SUM(CASE WHEN outcome='success' THEN 1 ELSE 0 END) as success,
      SUM(CASE WHEN outcome='fail'    THEN 1 ELSE 0 END) as fail,
      SUM(CASE WHEN outcome='partial' THEN 1 ELSE 0 END) as partial,
      SUM(CASE WHEN outcome='pending' THEN 1 ELSE 0 END) as pending
    FROM predictions
  `).get();
  res.json({ rows, total, stats });
});

// Tuning log
app.get('/api/tuning-log', (req, res) => {
  const rows = db.prepare('SELECT * FROM tuning_log ORDER BY timestamp DESC LIMIT 100').all();
  res.json(rows);
});

// Current weights
app.get('/api/weights', (req, res) => {
  res.json(loadWeights());
});

// Save weights manually
app.post('/api/weights', (req, res) => {
  const w = req.body;
  for (const [k,v] of Object.entries(w)) {
    if (k in DEFAULT_WEIGHTS && typeof v === 'number') {
      setWeight(k, Math.max(WEIGHT_MIN, Math.min(WEIGHT_MAX, v)));
    }
  }
  log(`Weights updated manually: ${JSON.stringify(w)}`);
  res.json({ ok:true, weights: loadWeights() });
});

// Reset weights
app.post('/api/weights/reset', (req, res) => {
  saveWeights({ ...DEFAULT_WEIGHTS });
  log('Weights reset to defaults');
  res.json({ ok:true, weights: loadWeights() });
});

// Save Telegram settings
app.post('/api/settings/telegram', (req, res) => {
  const { token, chatId, minScore, cooldown } = req.body;
  if (token   !== undefined) setSetting('tg_token',    token);
  if (chatId  !== undefined) setSetting('tg_chatid',   chatId);
  if (minScore!== undefined) setSetting('tg_minscore', minScore);
  if (cooldown!== undefined) setSetting('tg_cooldown', cooldown);
  log('Telegram settings updated');
  res.json({ ok:true });
});

// Get Telegram settings (token masked)
app.get('/api/settings/telegram', (req, res) => {
  const token = getSetting('tg_token') || '';
  res.json({
    token:     token ? token.slice(0,8)+'…' : '',
    hasToken:  !!token,
    chatId:    getSetting('tg_chatid')   || '',
    minScore:  getSetting('tg_minscore') || '7',
    cooldown:  getSetting('tg_cooldown') || '120'
  });
});

// Send test Telegram message
app.post('/api/settings/telegram/test', async (req, res) => {
  const token  = getSetting('tg_token');
  const chatId = getSetting('tg_chatid');
  if (!token || !chatId) return res.json({ ok:false, error:'Token or Chat ID not set' });
  const ok = await sendTelegram(token, chatId,
    '🚀 <b>CryptoRadar Backend is running 24/7!</b>\n\nYour server is alive and scanning Binance every 3 minutes.\nYou will receive alerts even when the browser is closed.');
  res.json({ ok });
});

// Force a scan immediately (for testing)
app.post('/api/scan/force', (req, res) => {
  runScan();
  res.json({ ok:true, message:'Scan triggered' });
});

// Export all data as JSON
app.get('/api/export', (req, res) => {
  const predictions = db.prepare('SELECT * FROM predictions ORDER BY timestamp DESC').all();
  const tuning_log  = db.prepare('SELECT * FROM tuning_log ORDER BY timestamp DESC').all();
  res.setHeader('Content-Disposition', 'attachment; filename="cryptoradar-export.json"');
  res.json({ exportDate: new Date().toISOString(), weights: loadWeights(), predictions, tuning_log });
});

// Clear all data
app.delete('/api/data', (req, res) => {
  db.exec("DELETE FROM predictions; DELETE FROM tuning_log; DELETE FROM alert_cooldown;");
  saveWeights({ ...DEFAULT_WEIGHTS });
  log('All data cleared');
  res.json({ ok:true });
});

// ══════════════════════════════════════════════════════════════════════════════
// 8. SCHEDULER — every 3 minutes
// ══════════════════════════════════════════════════════════════════════════════
cron.schedule('*/3 * * * *', () => {
  runScan();
});

// ══════════════════════════════════════════════════════════════════════════════
// 9. START
// ══════════════════════════════════════════════════════════════════════════════
const PORT = process.env.PORT || 3000;
app.listen(PORT, () => {
  log(`CryptoRadar backend listening on port ${PORT}`);
  log('Running first scan…');
  runScan();
});
