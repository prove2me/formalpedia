-- Prove2me | Definitions.hex_8e.hex_b0.Def_ChachaPolyCt_Budget
-- name    : ChachaPolyCt_Budget
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:24:59.768813+00:00
-- url     : https://prove2.me/theorems/8eb07979-6011-5910-8558-78c4c58f790d
-- title:
--   The memory a script can use, as a function of the public script
-- statement:
--   Upper bounds, computed from the script alone, on what the driver asks of the allocator, so that the goal's precondition can require enough memory without looking at secret data.
--   - `tokReqs`: the allocator requests one token makes (its buffers, through `OPENSSL_malloc` with its 8-byte prefix, and a 584-byte block per context it creates); `tableGrowReqs`: the growth of the driver's slot table.
--   - `budgetPhys args`, `budgetCount args`, `budgetBytes args`: physical memory and address-space credits (mappings and mapped bytes) for the error queue, the largest single token, the context table and `peakCtx args` live contexts, at the cost of one 584-byte context each (credits are refunded on release, so these do not grow with the script's length); `budgetR args`: the largest single request.
--
--   The costs per request (`mallocPhysCost`, `mapCountCost`, `mapByteCost`) are bundle `ChachaPolyCt_Heap`'s. The mission checked by execution that every request the driver makes on its battery is covered.
-- source:
--   the mission's driver, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), the allocator requests of a script (driver/script.c over the EVP_AEAD API and mallocng)

import Definitions.hex_fd.hex_05.Def_ChachaPolyCt_Script
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ

/-!
# The driver's allocator budget, as a function of the public script

The goal's precondition gives the allocator family (`HeapOk.init`) its credits: physical memory,
mappings, mapped bytes and the largest request. They must be functions of the public script alone.
This file lists every request the driver (`driver/script.c`) and the AEAD functions it calls can
make of the allocator while running a script, as an over-approximation, and costs them with the
allocator family's cost functions.

Credits are refunded when a block is released, so `budgetPhys`, `budgetCount` and `budgetBytes`
bound the credits of the blocks live at any one time: the error queue's first use,
the contexts (one 584-byte block each, at most `peakCtx` at once), the context table (every
growth request, at most `peakCtx + 1` slots), and the requests of the one token being run (the
driver releases all of them before the next token). They do not grow with the script's length.

Per token (`tokReqs`), following `script.c`:
- every `xalloc(n)` and `secret(n, room)` is `OPENSSL_malloc(max(n, room), at least 1)`, a `malloc`
  of 8 more bytes;
- `new`, `init`, `initd`: the key (`secret(k, 0)`) and the 576-byte context (`EVP_AEAD_CTX_new`'s
  `OPENSSL_malloc`, or the driver's `xalloc` for `init`);
- `seal`/`open`, `scatter`, `gather`: nonce, additional data, input (in place: `max(in, mo)`), the
  output unless in place, the tag or extra buffers;
- `sealv`, `openv`, `openvd`: the two size lists (`list`: `realloc` growth to capacities 4, 8, 16, …
  of 8-byte entries), the nonce, the `CRYPTO_IVEC` and `CRYPTO_IOVEC` arrays, every chunk (and its
  output unless in place), the tag; `EVP_AEAD_CTX_openv` with more than 16 iovecs adds a
  `24n`-byte copy (`OPENSSL_malloc`);
- a token the script language does not parse: at most the two size lists the C parser may build
  before failing, each at most one entry more than the token has commas.
Once per script: the context table (`realloc` growth to capacities 4, 8, … of 16-byte slots, at most
one slot more than the most contexts live at once, `peakCtx`) and the error queue's first use.

Every request is charged as made even when the driver exits before it (an upper bound).
-/

namespace ChachaPolyCt

/-- An allocator request: its size, and whether it is a `realloc` of a live block (which the
allocator family charges four more mappings). -/
structure Req where
  size : Nat
  grow : Bool

/-- `OPENSSL_malloc(max(n, 1))`, as `xalloc` and `secret` make it: a `malloc` of 8 more bytes. -/
def oReq (n : Nat) : Req := ⟨max n 1 + 8, false⟩

/-- The capacities an array grown by doubling from 4 reaches to hold `k` entries. -/
def capsUpTo (k : Nat) : List Nat :=
  if k = 0 then [] else go 4 (k + 1)
where
  go (c : Nat) : Nat → List Nat
    | 0 => [c]
    | fuel + 1 => if k ≤ c then [c] else c :: go (2 * c) fuel

/-- The `realloc` calls growing an array of `elt`-byte entries to hold `k` entries: the first from
`NULL`, the rest of a live block. -/
def growReqs (elt k : Nat) : List Req :=
  (capsUpTo k).zipIdx.map fun (c, i) => ⟨elt * c, i ≠ 0⟩

/-- The requests one parsed token makes. -/
def parsedReqs : Tok → List Req
  | .make _ _ k _ => [oReq k, oReq ctxSize']
  | .sealCall _ n ad i mo ip | .openCall _ n ad i mo ip =>
    [oReq n, oReq ad, oReq (if ip then max i mo else i)] ++ (if ip then [] else [oReq mo])
  | .scatter _ n ad i ex mt ip =>
    [oReq n, oReq ad, oReq i, oReq ex] ++ (if ip then [] else [oReq i]) ++ [oReq mt]
  | .gather _ n ad i tl ip =>
    [oReq n, oReq ad, oReq i, oReq tl] ++ (if ip then [] else [oReq i])
  | .sealv _ n mt ads ios ip => vecReqs n ads ios ip ++ [oReq mt]
  | .openv _ n ads ios ip =>
    vecReqs n ads ios ip ++ (if 16 < ios.length then [oReq (24 * ios.length)] else [])
  | .openvd _ n tl ads ios ip => vecReqs n ads ios ip ++ [oReq tl]
  | _ => []
where
  /-- `sizeof(EVP_AEAD_CTX)`. -/
  ctxSize' : Nat := 576
  /-- The vectored tokens' common requests. -/
  vecReqs (n : Nat) (ads ios : List Nat) (ip : Bool) : List Req :=
    growReqs 8 ads.length ++ growReqs 8 ios.length ++ [oReq n, oReq (16 * ads.length)] ++
      ads.map oReq ++ [oReq (24 * ios.length)] ++
      ios.flatMap (fun l => oReq l :: (if ip then [] else [oReq l]))

/-- The requests one token makes: as parsed, or (unparsed) the size lists the C parser may build
before failing. -/
def tokReqs (t : Bytes) : List Req :=
  match parseTok t with
  | some tok => parsedReqs tok
  | none =>
    let k := (t.filter (· = ascii ',')).length + 1
    growReqs 8 k ++ growReqs 8 k

/-- `t` creates a context (`new`, `init`, `initd`). -/
def isMake (t : Bytes) : Bool :=
  match parseTok t with
  | some (.make ..) => true
  | _ => false

/-- `t` releases a context (`free:S`). -/
def isFreeTok (t : Bytes) : Bool :=
  match parseTok t with
  | some (.free _) => true
  | _ => false

/-- The most contexts live at once while running `args` from `c` live contexts: every token that
creates a context counts one more (even when the creation fails), every `free:S` one fewer. An
upper bound on the driver's live contexts while it runs (a `free:S` of a slot holding no context
ends the run). -/
def ctxPeakFrom : List Bytes → Nat → Nat
  | [], c => c
  | t :: ts, c =>
    max c (ctxPeakFrom ts (if isMake t then c + 1 else if isFreeTok t then c - 1 else c))

/-- The most contexts live at once while running the script `args`. -/
def peakCtx (args : List Bytes) : Nat := ctxPeakFrom args 0

/-- The context table's growth requests while at most `peakCtx args` contexts are live at once
(the table takes the lowest free slot, so it never holds more than one slot beyond them). -/
def tableReqs (args : List Bytes) : List Req :=
  growReqs 16 (peakCtx args + 1)

/-- Every request of the script `args`: the context table's growth, then each token's. -/
def scriptReqs (args : List Bytes) : List Req :=
  tableReqs args ++ args.flatMap tokReqs

/-- Mapping and byte credits of a list of requests (a `realloc` of a live block: four more
mappings). -/
def reqsCount (rs : List Req) : Nat :=
  (rs.map fun r => mapCountCost r.size + if r.grow then 4 else 0).sum
def reqsBytes (rs : List Req) : Nat :=
  (rs.map fun r => mapByteCost r.size).sum
/-- Physical credits of a list of requests. -/
def reqsPhys (rs : List Req) : Nat :=
  (rs.map fun r => mallocPhysCost r.size).sum

/-- The credits: physical bytes, mappings and mapped bytes (the most that can be live at once, see
the module docstring), and the largest request. -/
def budgetPhys (args : List Bytes) : Nat :=
  errFirstPhys + peakCtx args * mallocPhysCost (oReq parsedReqs.ctxSize').size +
    reqsPhys (tableReqs args) + (args.map fun t => reqsPhys (tokReqs t)).foldl max 0
def budgetCount (args : List Bytes) : Nat :=
  errFirstCount + peakCtx args * mapCountCost (oReq parsedReqs.ctxSize').size +
    reqsCount (tableReqs args) + (args.map fun t => reqsCount (tokReqs t)).foldl max 0
def budgetBytes (args : List Bytes) : Nat :=
  errFirstBytes + peakCtx args * mapByteCost (oReq parsedReqs.ctxSize').size +
    reqsBytes (tableReqs args) + (args.map fun t => reqsBytes (tokReqs t)).foldl max 0
def budgetR (args : List Bytes) : Nat :=
  ((scriptReqs args).map Req.size).foldl max 584

end ChachaPolyCt


