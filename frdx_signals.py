"""
FRDX Crypto Pro Signals -> Telegram bot
--------------------------------------
TradingView indicator "FRDX BTC Pro Signals" ka same logic (8 checks ka score,
Normal / Strong signal, ATR wala SL + 3 Targets) Python me.
Delta Exchange ki free public API se candles leta hai aur signal aane par
Telegram par message bhejta hai.

Sirf Python ki built-in libraries use hoti hain, kuch install nahi karna.

Environment variables:
  TELEGRAM_TOKEN    BotFather se mila token            (zaroori)
  TELEGRAM_CHAT_ID  aapka Telegram chat id              (zaroori)
  SYMBOLS           comma se alag coins, default "BTCUSD,ETHUSD,SOLUSD,XRPUSD,ZECUSD,LTCUSD,DOGEUSD,BNBUSD"
  TIMEFRAME         default "15m"  (1m,3m,5m,15m,30m,1h,2h,4h,6h,1d)
  HTF               default "4h"   (higher timeframe trend filter)
  DELTA_API         default "https://api.india.delta.exchange"
  LOOP=1            script lagatar chalti rahe (phone / PC ke liye)
  LOOP_MINUTES=330  itne minute tak lagatar chalo, phir band (GitHub ke liye)
  TEST=1            sirf ek test message bhejo
"""

import bisect
import json
import os
import time
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

# ---------------- SETTINGS (indicator jaisi) ----------------
NORM_TH = 5
STRONG_TH = 7
EMA_FAST, EMA_SLOW, EMA_TREND = 9, 21, 200
RSI_LEN = 14
ST_FACTOR, ST_ATR = 3.0, 10
ADX_LEN, ADX_TH = 14, 20
VOL_LEN, VOL_MULT = 20, 1.5
ATR_LEN, SL_MULT = 14, 1.5
TP1_R, TP2_R, TP3_R = 1.0, 2.0, 3.0

DEFAULT_SYMBOLS = "BTCUSD,ETHUSD,SOLUSD,XRPUSD,ZECUSD,LTCUSD,DOGEUSD,BNBUSD"
SYMBOLS = [x.strip().upper() for x in os.environ.get("SYMBOLS", DEFAULT_SYMBOLS).split(",") if x.strip()]
TIMEFRAME = os.environ.get("TIMEFRAME", "15m")
HTF = os.environ.get("HTF", "4h")
API = os.environ.get("DELTA_API", "https://api.india.delta.exchange").rstrip("/")
TOKEN = os.environ.get("TELEGRAM_TOKEN", "")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "")
STATE_FILE = os.environ.get("STATE_FILE", os.path.join(os.path.dirname(os.path.abspath(__file__)), "state.json"))

LTF_BARS = 1500   # EMA 200 ko settle hone ke liye kaafi history
HTF_BARS = 400
MAX_LOOKBACK_BARS = 8  # bot late chale to bhi pichle itne candles ke signal bhej dega

RES_SEC = {"1m": 60, "3m": 180, "5m": 300, "15m": 900, "30m": 1800, "1h": 3600,
           "2h": 7200, "4h": 14400, "6h": 21600, "1d": 86400}
IST = timezone(timedelta(hours=5, minutes=30))


# ---------------- DATA ----------------
def http_json(url, data=None):
    req = urllib.request.Request(url, data=data, headers={"User-Agent": "frdx-signal-bot"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read().decode())


def fetch_candles(symbol, res, bars):
    """Sirf band ho chuki candles lautata hai (purani se nayi)."""
    step = RES_SEC[res]
    end = int(time.time())
    start = end - bars * step
    rows = {}
    chunk = 1000
    s = start
    while s < end:
        e = min(s + chunk * step, end)
        q = urllib.parse.urlencode({"resolution": res, "symbol": symbol, "start": s, "end": e})
        data = http_json(f"{API}/v2/history/candles?{q}")
        if not data.get("success", True):
            raise RuntimeError(f"Delta API error ({symbol}): {data}")
        for c in data.get("result") or []:
            rows[int(c["time"])] = c
        s = e
    now = time.time()
    out = []
    for t in sorted(rows):
        if t + step > now:  # abhi ban rahi candle chhod do (repaint nahi)
            continue
        c = rows[t]
        out.append({"time": t, "open": float(c["open"]), "high": float(c["high"]),
                    "low": float(c["low"]), "close": float(c["close"]),
                    "volume": float(c.get("volume") or 0)})
    if len(out) < 250:
        raise RuntimeError(f"{symbol} {res} ki sirf {len(out)} candles mili, kam se kam 250 chahiye")
    return out


# ---------------- INDICATORS (Pine jaise) ----------------
def _seeded_ma(src, n, alpha):
    """Pine ta.ema / ta.rma: pehle n values ka SMA se start, phir smoothing."""
    out = [None] * len(src)
    prev, buf = None, []
    for i, v in enumerate(src):
        if prev is None:
            if v is None:
                buf = []
                continue
            buf.append(v)
            if len(buf) == n:
                prev = sum(buf) / n
                out[i] = prev
        else:
            if v is None:
                out[i] = prev
                continue
            prev = alpha * v + (1 - alpha) * prev
            out[i] = prev
    return out


def ema(src, n):
    return _seeded_ma(src, n, 2.0 / (n + 1))


def rma(src, n):
    return _seeded_ma(src, n, 1.0 / n)


def sma(src, n):
    out = [None] * len(src)
    for i in range(n - 1, len(src)):
        w = src[i - n + 1:i + 1]
        if None not in w:
            out[i] = sum(w) / n
    return out


def true_range(h, l, c, handle_na):
    tr = []
    for i in range(len(c)):
        if i == 0:
            tr.append(h[0] - l[0] if handle_na else None)
        else:
            tr.append(max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1])))
    return tr


def rsi(c, n):
    up_src, dn_src = [None], [None]
    for i in range(1, len(c)):
        ch = c[i] - c[i - 1]
        up_src.append(max(ch, 0.0))
        dn_src.append(-min(ch, 0.0))
    up, dn = rma(up_src, n), rma(dn_src, n)
    out = []
    for u, d in zip(up, dn):
        if u is None or d is None:
            out.append(None)
        elif d == 0:
            out.append(100.0)
        elif u == 0:
            out.append(0.0)
        else:
            out.append(100 - 100 / (1 + u / d))
    return out


def macd_hist(c, fast=12, slow=26, sig=9):
    f, s = ema(c, fast), ema(c, slow)
    line = [None if a is None or b is None else a - b for a, b in zip(f, s)]
    sl = ema(line, sig)
    return [None if a is None or b is None else a - b for a, b in zip(line, sl)]


def supertrend_dir(h, l, c, factor, atr_len):
    atr = rma(true_range(h, l, c, True), atr_len)
    n = len(c)
    upper, lower, st, direction = [None] * n, [None] * n, [None] * n, [None] * n
    for i in range(n):
        if atr[i] is None:
            direction[i] = 1
            continue
        src = (h[i] + l[i]) / 2
        ub, lb = src + factor * atr[i], src - factor * atr[i]
        prev_l = lower[i - 1] if i > 0 and lower[i - 1] is not None else 0.0
        prev_u = upper[i - 1] if i > 0 and upper[i - 1] is not None else 0.0
        c1 = c[i - 1] if i > 0 else None
        lb = lb if (lb > prev_l or (c1 is not None and c1 < prev_l)) else prev_l
        ub = ub if (ub < prev_u or (c1 is not None and c1 > prev_u)) else prev_u
        lower[i], upper[i] = lb, ub
        prev_st = st[i - 1] if i > 0 else None
        if i == 0 or atr[i - 1] is None:
            d = 1
        elif prev_st == prev_u:
            d = -1 if c[i] > ub else 1
        else:
            d = 1 if c[i] < lb else -1
        direction[i] = d
        st[i] = lb if d == -1 else ub
    return direction


def dmi(h, l, c, n, smooth):
    plus_dm, minus_dm = [None], [None]
    for i in range(1, len(c)):
        up, dn = h[i] - h[i - 1], l[i - 1] - l[i]
        plus_dm.append(up if (up > dn and up > 0) else 0.0)
        minus_dm.append(dn if (dn > up and dn > 0) else 0.0)
    trur = rma(true_range(h, l, c, False), n)
    p_s, m_s = rma(plus_dm, n), rma(minus_dm, n)
    plus, minus, dx = [], [], []
    for t, p, m in zip(trur, p_s, m_s):
        if t is None or p is None or m is None or t == 0:
            plus.append(None); minus.append(None); dx.append(None)
            continue
        pp, mm = 100 * p / t, 100 * m / t
        s = pp + mm
        plus.append(pp); minus.append(mm)
        dx.append(abs(pp - mm) / (s if s != 0 else 1))
    adx = [None if v is None else 100 * v for v in rma(dx, smooth)]
    return plus, minus, adx


def gt(a, b):
    return a is not None and b is not None and a > b


def lt(a, b):
    return a is not None and b is not None and a < b


# ---------------- SIGNAL ENGINE ----------------
def compute(ltf, htf):
    o = [x["open"] for x in ltf]
    h = [x["high"] for x in ltf]
    l = [x["low"] for x in ltf]
    c = [x["close"] for x in ltf]
    v = [x["volume"] for x in ltf]
    t = [x["time"] for x in ltf]

    ema_f, ema_s, ema_t = ema(c, EMA_FAST), ema(c, EMA_SLOW), ema(c, EMA_TREND)
    r = rsi(c, RSI_LEN)
    hist = macd_hist(c)
    st_dir = supertrend_dir(h, l, c, ST_FACTOR, ST_ATR)
    di_p, di_m, adx = dmi(h, l, c, ADX_LEN, ADX_LEN)
    vol_avg = sma(v, VOL_LEN)
    atr = rma(true_range(h, l, c, True), ATR_LEN)

    # Higher timeframe: pichli BAND 4h candle ka EMA21 / EMA50 (repaint nahi)
    hc = [x["close"] for x in htf]
    ht = [x["time"] for x in htf]
    h_fast, h_slow = ema(hc, 21), ema(hc, 50)
    hstep = RES_SEC[HTF]

    def htf_vals(ts):
        idx = bisect.bisect_right(ht, ts) - 1
        if idx < 0:
            return None, None
        k = idx if ts >= ht[idx] + hstep else idx - 1  # containing bar se pichli band bar
        if k < 0:
            return None, None
        return h_fast[k], h_slow[k]

    last_sig = 0
    signals = []
    rows = []
    for i in range(len(c)):
        hf, hs = htf_vals(t[i])
        htf_bull, htf_bear = gt(hf, hs), lt(hf, hs)
        st_bull = st_dir[i] is not None and st_dir[i] < 0
        vol_spike = gt(v[i], None if vol_avg[i] is None else vol_avg[i] * VOL_MULT)
        hprev = hist[i - 1] if i > 0 else None

        bull = sum([
            gt(ema_f[i], ema_s[i]),
            gt(c[i], ema_t[i]),
            st_bull,
            gt(hist[i], 0) and gt(hist[i], hprev),
            gt(r[i], 50) and lt(r[i], 75),
            vol_spike and c[i] > o[i],
            htf_bull,
            gt(adx[i], ADX_TH) and gt(di_p[i], di_m[i]),
        ])
        bear = sum([
            lt(ema_f[i], ema_s[i]),
            lt(c[i], ema_t[i]),
            not st_bull,
            lt(hist[i], 0) and lt(hist[i], hprev),
            lt(r[i], 50) and gt(r[i], 25),
            vol_spike and c[i] < o[i],
            htf_bear,
            gt(adx[i], ADX_TH) and gt(di_m[i], di_p[i]),
        ])

        name = None
        if bull >= STRONG_TH and bear <= 2 and last_sig < 2:
            name, last_sig = "STRONG BUY", 2
        elif bull >= NORM_TH and bear <= 2 and last_sig <= 0:
            name, last_sig = "BUY", 1
        elif bear >= STRONG_TH and bull <= 2 and last_sig > -2:
            name, last_sig = "STRONG SELL", -2
        elif bear >= NORM_TH and bull <= 2 and last_sig >= 0:
            name, last_sig = "SELL", -1

        rows.append({"bull": bull, "bear": bear, "rsi": r[i], "adx": adx[i],
                     "htf": "UP" if htf_bull else "DOWN" if htf_bear else "SIDEWAYS",
                     "last_sig": last_sig})

        if name and atr[i] is not None:
            d = 1.0 if "BUY" in name else -1.0
            entry = c[i]
            sl = entry - d * atr[i] * SL_MULT
            risk = abs(entry - sl)
            signals.append({
                "time": t[i], "name": name, "entry": entry, "sl": sl,
                "tp1": entry + d * risk * TP1_R, "tp2": entry + d * risk * TP2_R,
                "tp3": entry + d * risk * TP3_R, "bull": bull, "bear": bear,
            })
    return signals, rows, t


# ---------------- TELEGRAM ----------------
def send_telegram(text):
    if not TOKEN or not CHAT_ID:
        print("[no telegram config]\n" + text)
        return
    data = urllib.parse.urlencode({"chat_id": CHAT_ID, "text": text}).encode()
    res = http_json(f"https://api.telegram.org/bot{TOKEN}/sendMessage", data=data)
    if not res.get("ok"):
        raise RuntimeError(f"Telegram error: {res}")


def fmt_price(x):
    a = abs(x)
    if a >= 1000:
        d = 1
    elif a >= 10:
        d = 2
    elif a >= 1:
        d = 3
    elif a >= 0.01:
        d = 5
    else:
        d = 8
    return f"{x:,.{d}f}"


def fmt_time(ts, step):
    close_t = datetime.fromtimestamp(ts + step, IST)
    return close_t.strftime("%d %b, %I:%M %p IST")


def signal_text(symbol, s, step):
    icon = {"STRONG BUY": "🟢🟢", "BUY": "🟢", "SELL": "🔴", "STRONG SELL": "🔴🔴"}[s["name"]]
    return (
        f"{icon} {s['name']}  {symbol} ({TIMEFRAME})\n\n"
        f"Entry: {fmt_price(s['entry'])}\n"
        f"Stop Loss: {fmt_price(s['sl'])}\n"
        f"T1: {fmt_price(s['tp1'])}\n"
        f"T2: {fmt_price(s['tp2'])}\n"
        f"T3: {fmt_price(s['tp3'])}\n\n"
        f"Score: Bull {s['bull']}/8 | Bear {s['bear']}/8\n"
        f"Candle close: {fmt_time(s['time'], step)}\n\n"
        f"Hamesha SL lagao."
    )


# ---------------- STATE ----------------
def load_state():
    try:
        with open(STATE_FILE) as f:
            st = json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {"timeframe": TIMEFRAME, "symbols": {}}
    if "symbols" not in st:  # purana (sirf BTC wala) format
        old = {}
        if st.get("symbol") and st.get("timeframe") == TIMEFRAME:
            old[st["symbol"]] = st.get("last_sent", 0)
        st = {"timeframe": st.get("timeframe"), "symbols": old}
    if st.get("timeframe") != TIMEFRAME:
        st = {"timeframe": TIMEFRAME, "symbols": {}}
    return st


def save_state(st):
    with open(STATE_FILE, "w") as f:
        json.dump(st, f, indent=2)


# ---------------- MAIN ----------------
SIG_NAMES = {2: "STRONG BUY", 1: "BUY", -1: "SELL", -2: "STRONG SELL", 0: "WAIT"}


def check_symbol(symbol, state, step):
    """Ek coin check karo. Naya coin ho to uski current halat lautao (welcome msg ke liye)."""
    ltf = fetch_candles(symbol, TIMEFRAME, LTF_BARS)
    htf = fetch_candles(symbol, HTF, HTF_BARS)
    signals, rows, times = compute(ltf, htf)
    last_t = times[-1]
    syms = state["symbols"]

    if symbol not in syms:  # pehli baar: purane signal mat bhejo, bas yaad rakho
        syms[symbol] = last_t
        r = rows[-1]
        return f"{symbol}: {SIG_NAMES[r['last_sig']]} (Bull {r['bull']}/8, Bear {r['bear']}/8, HTF {r['htf']})"

    oldest_ok = last_t - (MAX_LOOKBACK_BARS - 1) * step
    new = [s for s in signals if s["time"] > syms[symbol] and s["time"] >= oldest_ok]
    for s in new:
        send_telegram(signal_text(symbol, s, step))
        print("Sent:", symbol, s["name"], s["time"])
        syms[symbol] = s["time"]
        save_state(state)
    if not new:
        r = rows[-1]
        print(f"{symbol}: no new signal. Bull {r['bull']}/8 Bear {r['bear']}/8, candle {fmt_time(last_t, step)}")
    return None


def run_once():
    step = RES_SEC[TIMEFRAME]
    state = load_state()
    before = json.dumps(state, sort_keys=True)
    added, errors = [], []
    for symbol in SYMBOLS:
        try:
            info = check_symbol(symbol, state, step)
            if info:
                added.append(info)
        except Exception as e:  # ek coin fail ho to baaki chalte rahein
            errors.append(f"{symbol}: {e}")
            print("Error", symbol, e)

    if added:
        send_telegram(
            f"✅ FRDX Crypto bot: {len(added)} coin track hone lage ({TIMEFRAME}, HTF {HTF})\n\n"
            + "\n".join(added)
            + "\n\nAb inke har naye signal yahin aayenge."
        )
    if json.dumps(state, sort_keys=True) != before:
        save_state(state)
    if errors and len(errors) == len(SYMBOLS):
        raise RuntimeError("Saare coins fail: " + " | ".join(errors))


def main():
    if os.environ.get("TEST") == "1":
        send_telegram("🔔 Test message: FRDX Crypto bot Telegram se jud gaya hai.")
        return
    loop_min = os.environ.get("LOOP_MINUTES")
    if os.environ.get("LOOP") == "1" or loop_min:
        step = RES_SEC[TIMEFRAME]
        deadline = time.time() + float(loop_min) * 60 if loop_min else None
        while True:
            try:
                run_once()
            except Exception as e:  # net chala jaye to bhi loop chalta rahe
                print("Error:", e)
            now = time.time()
            nxt = (int(now) // step + 1) * step + 20  # candle close ke 20 sec baad
            if deadline and nxt > deadline:
                print("Loop time pura, agla run chalega.")
                break
            time.sleep(max(5, nxt - now))
    else:
        run_once()


if __name__ == "__main__":
    main()
"""
FRDX Crypto Pro Signals -> Telegram bot
--------------------------------------
TradingView indicator "FRDX BTC Pro Signals" ka same logic (8 checks ka score,
Normal / Strong signal, ATR wala SL + 3 Targets) Python me.
Delta Exchange ki free public API se candles leta hai aur signal aane par
Telegram par message bhejta hai.

Sirf Python ki built-in libraries use hoti hain, kuch install nahi karna.

Environment variables:
  TELEGRAM_TOKEN    BotFather se mila token            (zaroori)
  TELEGRAM_CHAT_ID  aapka Telegram chat id              (zaroori)
  SYMBOLS           comma se alag coins, default "BTCUSD,ETHUSD,SOLUSD,XRPUSD,ZECUSD,LTCUSD,DOGEUSD,BNBUSD"
  TIMEFRAME         default "15m"  (1m,3m,5m,15m,30m,1h,2h,4h,6h,1d)
  HTF               default "4h"   (higher timeframe trend filter)
  DELTA_API         default "https://api.india.delta.exchange"
  LOOP=1            script lagatar chalti rahe (phone / PC ke liye)
  TEST=1            sirf ek test message bhejo
"""

import bisect
import json
import os
import time
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone

# ---------------- SETTINGS (indicator jaisi) ----------------
NORM_TH = 5
STRONG_TH = 7
EMA_FAST, EMA_SLOW, EMA_TREND = 9, 21, 200
RSI_LEN = 14
ST_FACTOR, ST_ATR = 3.0, 10
ADX_LEN, ADX_TH = 14, 20
VOL_LEN, VOL_MULT = 20, 1.5
ATR_LEN, SL_MULT = 14, 1.5
TP1_R, TP2_R, TP3_R = 1.0, 2.0, 3.0

DEFAULT_SYMBOLS = "BTCUSD,ETHUSD,SOLUSD,XRPUSD,ZECUSD,LTCUSD,DOGEUSD,BNBUSD"
SYMBOLS = [x.strip().upper() for x in os.environ.get("SYMBOLS", DEFAULT_SYMBOLS).split(",") if x.strip()]
TIMEFRAME = os.environ.get("TIMEFRAME", "15m")
HTF = os.environ.get("HTF", "4h")
API = os.environ.get("DELTA_API", "https://api.india.delta.exchange").rstrip("/")
TOKEN = os.environ.get("TELEGRAM_TOKEN", "")
CHAT_ID = os.environ.get("TELEGRAM_CHAT_ID", "")
STATE_FILE = os.environ.get("STATE_FILE", os.path.join(os.path.dirname(os.path.abspath(__file__)), "state.json"))

LTF_BARS = 1500   # EMA 200 ko settle hone ke liye kaafi history
HTF_BARS = 400
MAX_LOOKBACK_BARS = 8  # bot late chale to bhi pichle itne candles ke signal bhej dega

RES_SEC = {"1m": 60, "3m": 180, "5m": 300, "15m": 900, "30m": 1800, "1h": 3600,
           "2h": 7200, "4h": 14400, "6h": 21600, "1d": 86400}
IST = timezone(timedelta(hours=5, minutes=30))


# ---------------- DATA ----------------
def http_json(url, data=None):
    req = urllib.request.Request(url, data=data, headers={"User-Agent": "frdx-signal-bot"})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read().decode())


def fetch_candles(symbol, res, bars):
    """Sirf band ho chuki candles lautata hai (purani se nayi)."""
    step = RES_SEC[res]
    end = int(time.time())
    start = end - bars * step
    rows = {}
    chunk = 1000
    s = start
    while s < end:
        e = min(s + chunk * step, end)
        q = urllib.parse.urlencode({"resolution": res, "symbol": symbol, "start": s, "end": e})
        data = http_json(f"{API}/v2/history/candles?{q}")
        if not data.get("success", True):
            raise RuntimeError(f"Delta API error ({symbol}): {data}")
        for c in data.get("result") or []:
            rows[int(c["time"])] = c
        s = e
    now = time.time()
    out = []
    for t in sorted(rows):
        if t + step > now:  # abhi ban rahi candle chhod do (repaint nahi)
            continue
        c = rows[t]
        out.append({"time": t, "open": float(c["open"]), "high": float(c["high"]),
                    "low": float(c["low"]), "close": float(c["close"]),
                    "volume": float(c.get("volume") or 0)})
    if len(out) < 250:
        raise RuntimeError(f"{symbol} {res} ki sirf {len(out)} candles mili, kam se kam 250 chahiye")
    return out


# ---------------- INDICATORS (Pine jaise) ----------------
def _seeded_ma(src, n, alpha):
    """Pine ta.ema / ta.rma: pehle n values ka SMA se start, phir smoothing."""
    out = [None] * len(src)
    prev, buf = None, []
    for i, v in enumerate(src):
        if prev is None:
            if v is None:
                buf = []
                continue
            buf.append(v)
            if len(buf) == n:
                prev = sum(buf) / n
                out[i] = prev
        else:
            if v is None:
                out[i] = prev
                continue
            prev = alpha * v + (1 - alpha) * prev
            out[i] = prev
    return out


def ema(src, n):
    return _seeded_ma(src, n, 2.0 / (n + 1))


def rma(src, n):
    return _seeded_ma(src, n, 1.0 / n)


def sma(src, n):
    out = [None] * len(src)
    for i in range(n - 1, len(src)):
        w = src[i - n + 1:i + 1]
        if None not in w:
            out[i] = sum(w) / n
    return out


def true_range(h, l, c, handle_na):
    tr = []
    for i in range(len(c)):
        if i == 0:
            tr.append(h[0] - l[0] if handle_na else None)
        else:
            tr.append(max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1])))
    return tr


def rsi(c, n):
    up_src, dn_src = [None], [None]
    for i in range(1, len(c)):
        ch = c[i] - c[i - 1]
        up_src.append(max(ch, 0.0))
        dn_src.append(-min(ch, 0.0))
    up, dn = rma(up_src, n), rma(dn_src, n)
    out = []
    for u, d in zip(up, dn):
        if u is None or d is None:
            out.append(None)
        elif d == 0:
            out.append(100.0)
        elif u == 0:
            out.append(0.0)
        else:
            out.append(100 - 100 / (1 + u / d))
    return out


def macd_hist(c, fast=12, slow=26, sig=9):
    f, s = ema(c, fast), ema(c, slow)
    line = [None if a is None or b is None else a - b for a, b in zip(f, s)]
    sl = ema(line, sig)
    return [None if a is None or b is None else a - b for a, b in zip(line, sl)]


def supertrend_dir(h, l, c, factor, atr_len):
    atr = rma(true_range(h, l, c, True), atr_len)
    n = len(c)
    upper, lower, st, direction = [None] * n, [None] * n, [None] * n, [None] * n
    for i in range(n):
        if atr[i] is None:
            direction[i] = 1
            continue
        src = (h[i] + l[i]) / 2
        ub, lb = src + factor * atr[i], src - factor * atr[i]
        prev_l = lower[i - 1] if i > 0 and lower[i - 1] is not None else 0.0
        prev_u = upper[i - 1] if i > 0 and upper[i - 1] is not None else 0.0
        c1 = c[i - 1] if i > 0 else None
        lb = lb if (lb > prev_l or (c1 is not None and c1 < prev_l)) else prev_l
        ub = ub if (ub < prev_u or (c1 is not None and c1 > prev_u)) else prev_u
        lower[i], upper[i] = lb, ub
        prev_st = st[i - 1] if i > 0 else None
        if i == 0 or atr[i - 1] is None:
            d = 1
        elif prev_st == prev_u:
            d = -1 if c[i] > ub else 1
        else:
            d = 1 if c[i] < lb else -1
        direction[i] = d
        st[i] = lb if d == -1 else ub
    return direction


def dmi(h, l, c, n, smooth):
    plus_dm, minus_dm = [None], [None]
    for i in range(1, len(c)):
        up, dn = h[i] - h[i - 1], l[i - 1] - l[i]
        plus_dm.append(up if (up > dn and up > 0) else 0.0)
        minus_dm.append(dn if (dn > up and dn > 0) else 0.0)
    trur = rma(true_range(h, l, c, False), n)
    p_s, m_s = rma(plus_dm, n), rma(minus_dm, n)
    plus, minus, dx = [], [], []
    for t, p, m in zip(trur, p_s, m_s):
        if t is None or p is None or m is None or t == 0:
            plus.append(None); minus.append(None); dx.append(None)
            continue
        pp, mm = 100 * p / t, 100 * m / t
        s = pp + mm
        plus.append(pp); minus.append(mm)
        dx.append(abs(pp - mm) / (s if s != 0 else 1))
    adx = [None if v is None else 100 * v for v in rma(dx, smooth)]
    return plus, minus, adx


def gt(a, b):
    return a is not None and b is not None and a > b


def lt(a, b):
    return a is not None and b is not None and a < b


# ---------------- SIGNAL ENGINE ----------------
def compute(ltf, htf):
    o = [x["open"] for x in ltf]
    h = [x["high"] for x in ltf]
    l = [x["low"] for x in ltf]
    c = [x["close"] for x in ltf]
    v = [x["volume"] for x in ltf]
    t = [x["time"] for x in ltf]

    ema_f, ema_s, ema_t = ema(c, EMA_FAST), ema(c, EMA_SLOW), ema(c, EMA_TREND)
    r = rsi(c, RSI_LEN)
    hist = macd_hist(c)
    st_dir = supertrend_dir(h, l, c, ST_FACTOR, ST_ATR)
    di_p, di_m, adx = dmi(h, l, c, ADX_LEN, ADX_LEN)
    vol_avg = sma(v, VOL_LEN)
    atr = rma(true_range(h, l, c, True), ATR_LEN)

    # Higher timeframe: pichli BAND 4h candle ka EMA21 / EMA50 (repaint nahi)
    hc = [x["close"] for x in htf]
    ht = [x["time"] for x in htf]
    h_fast, h_slow = ema(hc, 21), ema(hc, 50)
    hstep = RES_SEC[HTF]

    def htf_vals(ts):
        idx = bisect.bisect_right(ht, ts) - 1
        if idx < 0:
            return None, None
        k = idx if ts >= ht[idx] + hstep else idx - 1  # containing bar se pichli band bar
        if k < 0:
            return None, None
        return h_fast[k], h_slow[k]

    last_sig = 0
    signals = []
    rows = []
    for i in range(len(c)):
        hf, hs = htf_vals(t[i])
        htf_bull, htf_bear = gt(hf, hs), lt(hf, hs)
        st_bull = st_dir[i] is not None and st_dir[i] < 0
        vol_spike = gt(v[i], None if vol_avg[i] is None else vol_avg[i] * VOL_MULT)
        hprev = hist[i - 1] if i > 0 else None

        bull = sum([
            gt(ema_f[i], ema_s[i]),
            gt(c[i], ema_t[i]),
            st_bull,
            gt(hist[i], 0) and gt(hist[i], hprev),
            gt(r[i], 50) and lt(r[i], 75),
            vol_spike and c[i] > o[i],
            htf_bull,
            gt(adx[i], ADX_TH) and gt(di_p[i], di_m[i]),
        ])
        bear = sum([
            lt(ema_f[i], ema_s[i]),
            lt(c[i], ema_t[i]),
            not st_bull,
            lt(hist[i], 0) and lt(hist[i], hprev),
            lt(r[i], 50) and gt(r[i], 25),
            vol_spike and c[i] < o[i],
            htf_bear,
            gt(adx[i], ADX_TH) and gt(di_m[i], di_p[i]),
        ])

        name = None
        if bull >= STRONG_TH and bear <= 2 and last_sig < 2:
            name, last_sig = "STRONG BUY", 2
        elif bull >= NORM_TH and bear <= 2 and last_sig <= 0:
            name, last_sig = "BUY", 1
        elif bear >= STRONG_TH and bull <= 2 and last_sig > -2:
            name, last_sig = "STRONG SELL", -2
        elif bear >= NORM_TH and bull <= 2 and last_sig >= 0:
            name, last_sig = "SELL", -1

        rows.append({"bull": bull, "bear": bear, "rsi": r[i], "adx": adx[i],
                     "htf": "UP" if htf_bull else "DOWN" if htf_bear else "SIDEWAYS",
                     "last_sig": last_sig})

        if name and atr[i] is not None:
            d = 1.0 if "BUY" in name else -1.0
            entry = c[i]
            sl = entry - d * atr[i] * SL_MULT
            risk = abs(entry - sl)
            signals.append({
                "time": t[i], "name": name, "entry": entry, "sl": sl,
                "tp1": entry + d * risk * TP1_R, "tp2": entry + d * risk * TP2_R,
                "tp3": entry + d * risk * TP3_R, "bull": bull, "bear": bear,
            })
    return signals, rows, t


# ---------------- TELEGRAM ----------------
def send_telegram(text):
    if not TOKEN or not CHAT_ID:
        print("[no telegram config]\n" + text)
        return
    data = urllib.parse.urlencode({"chat_id": CHAT_ID, "text": text}).encode()
    res = http_json(f"https://api.telegram.org/bot{TOKEN}/sendMessage", data=data)
    if not res.get("ok"):
        raise RuntimeError(f"Telegram error: {res}")


def fmt_price(x):
    a = abs(x)
    if a >= 1000:
        d = 1
    elif a >= 10:
        d = 2
    elif a >= 1:
        d = 3
    elif a >= 0.01:
        d = 5
    else:
        d = 8
    return f"{x:,.{d}f}"


def fmt_time(ts, step):
    close_t = datetime.fromtimestamp(ts + step, IST)
    return close_t.strftime("%d %b, %I:%M %p IST")


def signal_text(symbol, s, step):
    icon = {"STRONG BUY": "🟢🟢", "BUY": "🟢", "SELL": "🔴", "STRONG SELL": "🔴🔴"}[s["name"]]
    return (
        f"{icon} {s['name']}  {symbol} ({TIMEFRAME})\n\n"
        f"Entry: {fmt_price(s['entry'])}\n"
        f"Stop Loss: {fmt_price(s['sl'])}\n"
        f"T1: {fmt_price(s['tp1'])}\n"
        f"T2: {fmt_price(s['tp2'])}\n"
        f"T3: {fmt_price(s['tp3'])}\n\n"
        f"Score: Bull {s['bull']}/8 | Bear {s['bear']}/8\n"
        f"Candle close: {fmt_time(s['time'], step)}\n\n"
        f"Hamesha SL lagao."
    )


# ---------------- STATE ----------------
def load_state():
    try:
        with open(STATE_FILE) as f:
            st = json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {"timeframe": TIMEFRAME, "symbols": {}}
    if "symbols" not in st:  # purana (sirf BTC wala) format
        old = {}
        if st.get("symbol") and st.get("timeframe") == TIMEFRAME:
            old[st["symbol"]] = st.get("last_sent", 0)
        st = {"timeframe": st.get("timeframe"), "symbols": old}
    if st.get("timeframe") != TIMEFRAME:
        st = {"timeframe": TIMEFRAME, "symbols": {}}
    return st


def save_state(st):
    with open(STATE_FILE, "w") as f:
        json.dump(st, f, indent=2)


# ---------------- MAIN ----------------
SIG_NAMES = {2: "STRONG BUY", 1: "BUY", -1: "SELL", -2: "STRONG SELL", 0: "WAIT"}


def check_symbol(symbol, state, step):
    """Ek coin check karo. Naya coin ho to uski current halat lautao (welcome msg ke liye)."""
    ltf = fetch_candles(symbol, TIMEFRAME, LTF_BARS)
    htf = fetch_candles(symbol, HTF, HTF_BARS)
    signals, rows, times = compute(ltf, htf)
    last_t = times[-1]
    syms = state["symbols"]

    if symbol not in syms:  # pehli baar: purane signal mat bhejo, bas yaad rakho
        syms[symbol] = last_t
        r = rows[-1]
        return f"{symbol}: {SIG_NAMES[r['last_sig']]} (Bull {r['bull']}/8, Bear {r['bear']}/8, HTF {r['htf']})"

    oldest_ok = last_t - (MAX_LOOKBACK_BARS - 1) * step
    new = [s for s in signals if s["time"] > syms[symbol] and s["time"] >= oldest_ok]
    for s in new:
        send_telegram(signal_text(symbol, s, step))
        print("Sent:", symbol, s["name"], s["time"])
        syms[symbol] = s["time"]
        save_state(state)
    if not new:
        r = rows[-1]
        print(f"{symbol}: no new signal. Bull {r['bull']}/8 Bear {r['bear']}/8, candle {fmt_time(last_t, step)}")
    return None


def run_once():
    step = RES_SEC[TIMEFRAME]
    state = load_state()
    before = json.dumps(state, sort_keys=True)
    added, errors = [], []
    for symbol in SYMBOLS:
        try:
            info = check_symbol(symbol, state, step)
            if info:
                added.append(info)
        except Exception as e:  # ek coin fail ho to baaki chalte rahein
            errors.append(f"{symbol}: {e}")
            print("Error", symbol, e)

    if added:
        send_telegram(
            f"✅ FRDX Crypto bot: {len(added)} coin track hone lage ({TIMEFRAME}, HTF {HTF})\n\n"
            + "\n".join(added)
            + "\n\nAb inke har naye signal yahin aayenge."
        )
    if json.dumps(state, sort_keys=True) != before:
        save_state(state)
    if errors and len(errors) == len(SYMBOLS):
        raise RuntimeError("Saare coins fail: " + " | ".join(errors))


def main():
    if os.environ.get("TEST") == "1":
        send_telegram("🔔 Test message: FRDX Crypto bot Telegram se jud gaya hai.")
        return
    if os.environ.get("LOOP") == "1":
        step = RES_SEC[TIMEFRAME]
        while True:
            try:
                run_once()
            except Exception as e:  # net chala jaye to bhi loop chalta rahe
                print("Error:", e)
            now = time.time()
            nxt = (int(now) // step + 1) * step + 20  # candle close ke 20 sec baad
            time.sleep(max(5, nxt - now))
    else:
        run_once()


if __name__ == "__main__":
    main()
