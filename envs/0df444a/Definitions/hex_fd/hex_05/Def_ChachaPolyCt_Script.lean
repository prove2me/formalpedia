-- Prove2me | Definitions.hex_fd.hex_05.Def_ChachaPolyCt_Script
-- name    : ChachaPolyCt_Script
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:21:58.596125+00:00
-- url     : https://prove2.me/theorems/fd05c9fd-72f1-5d69-bc48-d3fe7c35fb73
-- title:
--   The driver's script language and its reference interpreter
-- statement:
--   The script language of `driver/script.c`, token for token, and an interpreter that computes what the driver does with a script and its standard input.
--   - **Tokens.** `parseTok` reads one command-line argument (cut at its first zero byte) into a `Tok`: `new`/`init`/`initd` (create a context of a kind `Aead`, ChaCha20-Poly1305 or XChaCha20-Poly1305, with a key length and tag length), `zero`, `free`, `seal`, `open`, `scatter`, `gather`, `sealv`, `openv`, `openvd`, `aead`, `getiv`, `taglen`, `query`, `err`, `clear`; decimal fields are capped at $2^{40}$ (at $2^{64}-1$ for `taglen`'s two sizes), and a token over its cap does not parse.
--   - **State.** `St`: the context slots (a free slot or a context `Ctx`: kind, key bytes, tag length, whether it was zeroed) and the read position in standard input. New contexts take the lowest free slot (`lowestFree`), appending one when none is free.
--   - **Steps.** `tokStep stdin st tok` is `none` exactly where the driver exits early (a malformed token, a use of a free or zeroed slot, standard input too short), else the new state and, for an authenticating call, its verdict. The verdicts are `openOk`, `gatherOk`, `openvOk`, `openvdOk`: the length checks `EVP_AEAD_CTX_open` and its siblings make, and `detachedOk`, whether the tag is RFC 8439's (AEAD_XChaCha20_Poly1305's for an XChaCha context) for the nonce, additional data and ciphertext, computed with the published reference functions (bundles `ChachaPolyBoringssl_Rfc8439`, `ChachaPolyBoringssl_XChacha`, `Poly1305Boringssl_Rfc8439`).
--   - **Verdicts.** `verdicts args stdin`: the verdicts of the script `args` in order, up to the token at which the driver stops.
--
--   The mission checked this interpreter against the driver run under qemu and against a Python reference on 4,000 scripts, malformed tokens included.
-- source:
--   the mission's driver, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), the script language of driver/script.c

import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha

/-!
# The script language of the constant-time driver

The driver (`driver/script.c`) runs a script of BoringSSL `EVP_AEAD` calls given on its command
line, one token per argument, and reads every key, nonce, associated-data chunk, input and tag from
standard input, in script order. This file states the language: how a token parses, which standard
input bytes each call reads, and the reference interpreter whose verdicts (did each authenticating
call succeed) are part of the public view of the constant-time statement.

Tokens (fields are decimal; `L` is `-` or a comma-separated list; `A` is `c` for
ChaCha20-Poly1305 or `x` for XChaCha20-Poly1305; a trailing `:p` means in place):
`new:A:K:T`, `init:A:K:T`, `initd:A:K:T:D` (`D` is `o` or `s`), `zero:S`, `free:S`,
`seal:S:N:AD:IN:MO`, `open:S:N:AD:IN:MO`, `scatter:S:N:AD:IN:EX:MT`, `gather:S:N:AD:IN:T`,
`sealv:S:N:MT:L:L`, `openv:S:N:L:L`, `openvd:S:N:T:L:L`, `aead:S`, `getiv:S`, `taglen:S:IN:EX`,
`query:A`, `err`, `clear`.
-/

namespace ChachaPolyCt

open ChachaPolyBoringssl

/-- Byte strings. -/
abbrev Bytes := List (BitVec 8)

/-- The byte of an ASCII character. -/
def ascii (c : Char) : BitVec 8 := BitVec.ofNat 8 c.toNat

/-- The bytes of an ASCII string. -/
def asciiBytes (s : String) : Bytes := s.toList.map ascii

/-- `MAXLEN` of `script.c`: the largest buffer size a field may name, `2^40`. -/
def maxLen : Nat := 2 ^ 40

/-- `SIZE_MAX` on AArch64, `2^64 - 1`. -/
def sizeMax : Nat := 2 ^ 64 - 1

/-! ## Parsing -/

/-- The value of a decimal digit byte. -/
def digit? (b : BitVec 8) : Option Nat :=
  if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48) else none

/-- The digits at the head of `s` (as `script.c`'s `num` loop): the value so far `x`, whether any
digit was read, and the rest; `none` once the value would exceed `max`. -/
def digits (max : Nat) : Nat → Bool → Bytes → Option (Nat × Bool × Bytes)
  | x, any, [] => some (x, any, [])
  | x, any, b :: bs =>
    match digit? b with
    | some d => if x * 10 + d > max then none else digits max (x * 10 + d) true bs
    | none => some (x, any, b :: bs)

/-- `num` of `script.c`: at least one digit, value at most `max`, followed by `:`, `,` or the end
of the token. Returns the value and the rest, starting at the delimiter. -/
def num (max : Nat) (s : Bytes) : Option (Nat × Bytes) :=
  match digits max 0 false s with
  | some (x, true, []) => some (x, [])
  | some (x, true, b :: bs) =>
    if b = ascii ':' ∨ b = ascii ',' then some (x, b :: bs) else none
  | _ => none

/-- `field` of `script.c`: `:` followed by a `num`. -/
def field (max : Nat) : Bytes → Option (Nat × Bytes)
  | b :: bs => if b = ascii ':' then num max bs else none
  | [] => none

/-- The rest of a comma-separated list after its first element. -/
def listRest : Nat → Bytes → Option (List Nat × Bytes)
  | 0, _ => none
  | fuel + 1, s =>
    match num maxLen s with
    | none => none
    | some (v, b :: bs) =>
      if b = ascii ',' then (listRest fuel bs).map fun (vs, r) => (v :: vs, r)
      else some ([v], b :: bs)
    | some (v, []) => some ([v], [])

/-- `list` of `script.c`: `:` followed by `-` (the empty list, then `:` or the end) or a
comma-separated list of `num maxLen`. -/
def list : Bytes → Option (List Nat × Bytes)
  | b :: bs =>
    if b = ascii ':' then
      match bs with
      | c :: cs =>
        if c = ascii '-' then
          match cs with
          | [] => some ([], [])
          | d :: ds => if d = ascii ':' then some ([], d :: ds) else none
        else listRest (bs.length + 1) bs
      | [] => none
    else none
  | [] => none

/-- `inplace_tail` of `script.c`: nothing (`false`) or exactly `:p` (`true`). -/
def inplaceTail : Bytes → Option Bool
  | [] => some false
  | s => if s = asciiBytes ":p" then some true else none

/-- The two AEADs. -/
inductive Aead
  | chacha
  | xchacha
  deriving DecidableEq, Repr

/-- `aead_of` of `script.c`. -/
def aeadOf (b : BitVec 8) : Option Aead :=
  if b = ascii 'c' then some .chacha else if b = ascii 'x' then some .xchacha else none

/-- How a context is made: `EVP_AEAD_CTX_new`, `EVP_AEAD_CTX_init`, or
`EVP_AEAD_CTX_init_with_direction` (`true`: seal). -/
inductive Make
  | new
  | init
  | initd (forSeal : Bool)
  deriving DecidableEq, Repr

/-- One parsed token. Slot fields are indices into the driver's context table. -/
inductive Tok
  | make (m : Make) (a : Aead) (keyLen tagLen : Nat)
  | sealCall (s nonceLen adLen inLen maxOut : Nat) (inplace : Bool)
  | openCall (s nonceLen adLen inLen maxOut : Nat) (inplace : Bool)
  | scatter (s nonceLen adLen inLen extraLen maxTag : Nat) (inplace : Bool)
  | gather (s nonceLen adLen inLen tagLen : Nat) (inplace : Bool)
  | sealv (s nonceLen maxTag : Nat) (ads ios : List Nat) (inplace : Bool)
  | openv (s nonceLen : Nat) (ads ios : List Nat) (inplace : Bool)
  | openvd (s nonceLen tagLen : Nat) (ads ios : List Nat) (inplace : Bool)
  | zero (s : Nat)
  | free (s : Nat)
  | aead (s : Nat)
  | getiv (s : Nat)
  | taglen (s inLen extraLen : Nat)
  | query (a : Aead)
  | err
  | clear
  deriving Repr

/-- `t` starts with the ASCII string `p`; returns the rest. -/
def prefix? (p : String) (t : Bytes) : Option Bytes :=
  if t.take p.length = asciiBytes p then some (t.drop p.length) else none

/-- `n` fields of `num maxLen`, each after a `:`. -/
def fields : Nat → Bytes → Option (List Nat × Bytes)
  | 0, s => some ([], s)
  | n + 1, s => do
    let (v, r) ← field maxLen s
    let (vs, r') ← fields n r
    pure (v :: vs, r')

/-- The body of `new:`, `init:` or `initd:` after the keyword (which ends before the `:`). -/
def parseMake (m : Bool → Make) (isInitd : Bool) (s : Bytes) : Option Tok := do
  let (a, s) ← match s with
    | c :: b :: r => if c = ascii ':' then (aeadOf b).map fun a => (a, r) else none
    | _ => none
  let (k, s) ← field maxLen s
  let (tl, s) ← field maxLen s
  if isInitd then
    match s with
    | [c, d] =>
      if c = ascii ':' ∧ (d = ascii 'o' ∨ d = ascii 's') then pure (.make (m (d = ascii 's')) a k tl)
      else none
    | _ => none
  else if s = [] then pure (.make (m false) a k tl) else none

/-- One token, as `script.c`'s `step` reads it (the C string ends at the first zero byte). -/
def parseTok (t0 : Bytes) : Option Tok :=
  let t := t0.takeWhile (· ≠ 0)
  if let some r := prefix? "new" t then
    if (t.take 4) = asciiBytes "new:" then parseMake (fun _ => .new) false r else none
  else if (t.take 5) = asciiBytes "init:" then parseMake (fun _ => .init) false (t.drop 4)
  else if (t.take 6) = asciiBytes "initd:" then parseMake .initd true (t.drop 5)
  else if let some r := prefix? "seal:" t then do
    let (vs, r) ← fields 5 (ascii ':' :: r)
    let ip ← inplaceTail r
    match vs with
    | [s, n, ad, i, mo] => pure (.sealCall s n ad i mo ip)
    | _ => none
  else if let some r := prefix? "open:" t then do
    let (vs, r) ← fields 5 (ascii ':' :: r)
    let ip ← inplaceTail r
    match vs with
    | [s, n, ad, i, mo] => pure (.openCall s n ad i mo ip)
    | _ => none
  else if let some r := prefix? "scatter:" t then do
    let (vs, r) ← fields 6 (ascii ':' :: r)
    let ip ← inplaceTail r
    match vs with
    | [s, n, ad, i, ex, mt] => pure (.scatter s n ad i ex mt ip)
    | _ => none
  else if let some r := prefix? "gather:" t then do
    let (vs, r) ← fields 5 (ascii ':' :: r)
    let ip ← inplaceTail r
    match vs with
    | [s, n, ad, i, tl] => pure (.gather s n ad i tl ip)
    | _ => none
  else if let some r := prefix? "sealv:" t then do
    let (vs, r) ← fields 3 (ascii ':' :: r)
    let (ads, r) ← list r
    let (ios, r) ← list r
    let ip ← inplaceTail r
    match vs with
    | [s, n, mt] => pure (.sealv s n mt ads ios ip)
    | _ => none
  else if let some r := prefix? "openv:" t then do
    let (vs, r) ← fields 2 (ascii ':' :: r)
    let (ads, r) ← list r
    let (ios, r) ← list r
    let ip ← inplaceTail r
    match vs with
    | [s, n] => pure (.openv s n ads ios ip)
    | _ => none
  else if let some r := prefix? "openvd:" t then do
    let (vs, r) ← fields 3 (ascii ':' :: r)
    let (ads, r) ← list r
    let (ios, r) ← list r
    let ip ← inplaceTail r
    match vs with
    | [s, n, tl] => pure (.openvd s n tl ads ios ip)
    | _ => none
  else if let some r := prefix? "zero:" t then
    match fields 1 (ascii ':' :: r) with | some ([s], []) => some (.zero s) | _ => none
  else if let some r := prefix? "free:" t then
    match fields 1 (ascii ':' :: r) with | some ([s], []) => some (.free s) | _ => none
  else if let some r := prefix? "aead:" t then
    match fields 1 (ascii ':' :: r) with | some ([s], []) => some (.aead s) | _ => none
  else if let some r := prefix? "getiv:" t then
    match fields 1 (ascii ':' :: r) with | some ([s], []) => some (.getiv s) | _ => none
  else if let some r := prefix? "taglen:" t then do
    let (s, r) ← field maxLen (ascii ':' :: r)
    let (i, r) ← field sizeMax r
    let (ex, r) ← field sizeMax r
    if r = [] then pure (.taglen s i ex) else none
  else if let some r := prefix? "query:" t then
    match r with
    | [b] => (aeadOf b).map .query
    | _ => none
  else if t = asciiBytes "err" then some .err
  else if t = asciiBytes "clear" then some .clear
  else none

/-! ## The reference interpreter -/

/-- A context as the driver holds it: its AEAD, key, tag length, whether `EVP_AEAD_CTX_zero` has
cleared it. -/
structure Ctx where
  aead : Aead
  key : Bytes
  tagLen : Nat
  zeroed : Bool

/-- The driver's state between tokens: the context table (`none` is a free slot) and how many
bytes of standard input have been read. -/
structure St where
  slots : List (Option Ctx)
  pos : Nat

/-- The next `n` bytes of standard input, if there are that many. -/
def take? (stdin : Bytes) (st : St) (n : Nat) : Option (Bytes × St) :=
  if st.pos + n ≤ stdin.length then some ((stdin.drop st.pos).take n, { st with pos := st.pos + n })
  else none

/-- Successive reads of the listed sizes. -/
def takeAll (stdin : Bytes) : St → List Nat → Option (List Bytes × St)
  | st, [] => some ([], st)
  | st, n :: ns => do
    let (b, st) ← take? stdin st n
    let (bs, st) ← takeAll stdin st ns
    pure (b :: bs, st)

/-- The live (`any = false`) or live-or-zeroed (`any = true`) context in slot `s`. -/
def slot? (st : St) (s : Nat) (any : Bool) : Option Ctx :=
  match st.slots[s]? with
  | some (some c) => if !c.zeroed || any then some c else none
  | _ => none

/-- BoringSSL's limit on one ChaCha20-Poly1305 call, `2^32 * 64 - 64` bytes
(`chacha20_poly1305_sealv`/`openv_detached`: `CIPHER_R_TOO_LARGE` at or above it). -/
def callLimit : Nat := 2 ^ 32 * 64 - 64

/-- The key and nonce the ChaCha20-Poly1305 core receives: for XChaCha20-Poly1305 the HChaCha20
subkey and the derived 12-byte nonce. -/
def coreKeyNonce (c : Ctx) (nonce : Bytes) : Bytes × Bytes :=
  match c.aead with
  | .chacha => (c.key, nonce)
  | .xchacha => (xSubkey c.key nonce, xNonce nonce)

/-- The nonce length each AEAD accepts. -/
def nonceLen : Aead → Nat
  | .chacha => 12
  | .xchacha => 24

/-- `chacha20_poly1305_openv_detached` (and its XChaCha20 wrapper) accepts: nonce of the right
length, tag of the context's length, at most the call limit, and the tag equals the first
`tagLen` bytes of the RFC 8439 tag over `ad` and the ciphertext. -/
def detachedOk (c : Ctx) (nonce ad ct tag : Bytes) : Bool :=
  nonce.length = nonceLen c.aead && tag.length = c.tagLen && decide (ct.length < callLimit) &&
    let (k, n) := coreKeyNonce c nonce
    (aeadTag k n ad ct).take c.tagLen = tag

/-- `EVP_AEAD_MAX_OPEN_OVERHEAD`. -/
def maxOpenOverhead : Nat := 320

/-- Every list of chunk sizes is valid for BoringSSL's `iovec::IsValid` (its total fits a
`size_t`). -/
def sizesValid (ns : List Nat) : Bool := decide (ns.sum ≤ sizeMax)

/-- `EVP_AEAD_CTX_open`'s verdict on the nonce, additional data and input `inp` (ciphertext
followed by the tag) with an output buffer of `mo` bytes. -/
def openOk (c : Ctx) (nonce ad inp : Bytes) (mo : Nat) : Bool :=
  let i := inp.length
  decide (c.tagLen ≤ i) && decide (i - c.tagLen ≤ mo) &&
    detachedOk c nonce ad (inp.take (i - c.tagLen)) (inp.drop (i - c.tagLen))

/-- `EVP_AEAD_CTX_open_gather`'s verdict (ciphertext `inp`, tag `tag`). -/
def gatherOk (c : Ctx) (nonce ad inp tag : Bytes) : Bool :=
  decide (tag.length ≤ maxOpenOverhead) && detachedOk c nonce ad inp tag

/-- `EVP_AEAD_CTX_openv`'s verdict: additional-data chunks `ads`, data chunks `ios` whose
concatenation ends with the tag. -/
def openvOk (c : Ctx) (nonce : Bytes) (ads ios : List Bytes) : Bool :=
  let data := ios.flatten
  let cut := data.length - c.tagLen
  sizesValid (ads.map List.length) && sizesValid (ios.map List.length) &&
    decide (c.tagLen ≤ data.length) && detachedOk c nonce ads.flatten (data.take cut) (data.drop cut)

/-- `EVP_AEAD_CTX_openv_detached`'s verdict (data chunks `ios`, separate tag `tag`). -/
def openvdOk (c : Ctx) (nonce : Bytes) (ads ios : List Bytes) (tag : Bytes) : Bool :=
  sizesValid (ads.map List.length) && sizesValid (ios.map List.length) &&
    decide (tag.length ≤ maxOpenOverhead) && detachedOk c nonce ads.flatten ios.flatten tag

/-- The lowest free slot, or the end of the table. -/
def lowestFree (slots : List (Option Ctx)) : Nat :=
  (slots.findIdx? (·.isNone)).getD slots.length

/-- One token's effect: the new state and the verdict of an authenticating call (`open`,
`gather`, `openv`, `openvd`), or `none` where the driver exits (a malformed token, a bad slot,
short standard input). -/
def stepTok (stdin : Bytes) (st : St) : Tok → Option (St × Option Bool)
  | .make _ a k tl => do
    let s := lowestFree st.slots
    let slots := if s = st.slots.length then st.slots ++ [none] else st.slots
    let (key, st) ← take? stdin { st with slots := slots } k
    if k = 32 ∧ tl ≤ 16 then
      pure ({ st with slots := st.slots.set s (some ⟨a, key, if tl = 0 then 16 else tl, false⟩) },
        none)
    else pure (st, none)
  | .sealCall s n ad i _ _ => do
    let _ ← slot? st s false
    let (_, st) ← takeAll stdin st [n, ad, i]
    pure (st, none)
  | .scatter s n ad i ex _ _ => do
    let _ ← slot? st s false
    let (_, st) ← takeAll stdin st [n, ad, i, ex]
    pure (st, none)
  | .sealv s n _ ads ios _ => do
    let _ ← slot? st s false
    let (_, st) ← takeAll stdin st ([n] ++ ads ++ ios)
    pure (st, none)
  | .openCall s n ad i mo _ => do
    let c ← slot? st s false
    let (bs, st) ← takeAll stdin st [n, ad, i]
    match bs with
    | [nonce, adb, inp] => pure (st, some (openOk c nonce adb inp mo))
    | _ => none
  | .gather s n ad i tl _ => do
    let c ← slot? st s false
    let (bs, st) ← takeAll stdin st [n, ad, i, tl]
    match bs with
    | [nonce, adb, inp, tag] => pure (st, some (gatherOk c nonce adb inp tag))
    | _ => none
  | .openv s n ads ios _ => do
    let c ← slot? st s false
    let (bs, st) ← takeAll stdin st ([n] ++ ads ++ ios)
    pure (st, some (openvOk c (bs.headD []) ((bs.drop 1).take ads.length)
      (bs.drop (1 + ads.length))))
  | .openvd s n tl ads ios _ => do
    let c ← slot? st s false
    let (bs, st) ← takeAll stdin st ([n] ++ ads ++ ios ++ [tl])
    pure (st, some (openvdOk c (bs.headD []) ((bs.drop 1).take ads.length)
      ((bs.drop (1 + ads.length)).take ios.length) ((bs.drop (1 + ads.length + ios.length)).headD [])))
  | .zero s => do
    let c ← slot? st s false
    pure ({ st with slots := st.slots.set s (some { c with zeroed := true }) }, none)
  | .free s => do
    let _ ← slot? st s true
    pure ({ st with slots := st.slots.set s none }, none)
  | .aead s => do
    let _ ← slot? st s true
    pure (st, none)
  | .getiv s => do
    let _ ← slot? st s false
    pure (st, none)
  | .taglen s _ _ => do
    let _ ← slot? st s false
    pure (st, none)
  | .query _ => some (st, none)
  | .err => some (st, none)
  | .clear => some (st, none)

/-- The verdicts of a script's authenticating calls, in order, up to the token at which the
driver exits (if any). -/
def verdictsFrom (stdin : Bytes) : St → List Bytes → List Bool
  | _, [] => []
  | st, t :: ts =>
    match parseTok t with
    | none => []
    | some tok =>
      match stepTok stdin st tok with
      | none => []
      | some (st', v) => v.toList ++ verdictsFrom stdin st' ts

/-- The verdicts of the script `args` (the driver's `argv[1..]`) on standard input `stdin`. -/
def verdicts (args : List Bytes) (stdin : Bytes) : List Bool :=
  verdictsFrom stdin ⟨[], 0⟩ args

end ChachaPolyCt


