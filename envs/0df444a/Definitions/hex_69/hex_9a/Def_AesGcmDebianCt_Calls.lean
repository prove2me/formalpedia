-- Prove2me | Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
-- name    : AesGcmDebianCt_Calls
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T23:35:16.937231+00:00
-- url     : https://prove2.me/theorems/699a0524-b347-58f1-9664-dc2441aa6710
-- title:
--   Constant time at a call for Debian OpenSSL's AArch64 AES-GCM: relational call contracts
-- statement:
--   The judgment in which the goal and every milestone of the mission are stated, and one post-condition per function. It builds on bundle `AesGcmDebianCt_Spec` (the library `lib`, the hypotheses `EnvOk`, the hook arities `arity`, the preconditions and public data) and on the leakage model of bundle `Arm64_Leakage` (`Leakage.ObsEquiv`: every observation sequence of a run from one state, stopped by one condition, is one of a run from the other state, stopped by the other condition, and each run has stopped exactly when the other has; and the same the other way round).
--
--   **Why a second judgment.** The judgments of `AesGcmDebianCt_Spec` (`ctInternalOk`, `ctPublicOk`, built on `Leakage.ct_subroutine_ok`) compare two runs from entry states that differ only in memory, observed until they return. A caller cannot use them at a call: its two runs reach the call with registers that already differ (left by earlier code), and it needs to know how the call returns before it can follow its own two runs further. The judgments here are about two runs at a call, and follow them past the return.
--
--   **At a call.**
--   - `StopCompat stop₁ stop₂`: the two stopping conditions agree on any two states with the same program counter, stack pointer and status.
--   - `Entry2 pl ex a c₁ c₂`: both states are at address `a`, running, with the code of the placed library loaded, the same stack pointer, 16-byte aligned, and the same link register `x30`.
--   - `ArgsEq n c₁ c₂`: the registers `x0 … x(n-1)` agree. Nothing is assumed of the other registers, the vector registers or the flags.
--   - `Ret pl ex c f`: `f` is a return from the call entered at `c`: its program counter is `c`'s `x30`, its stack pointer `c`'s, it is running with the code loaded, and `x19`–`x29` hold their values in `c`.
--   - `CallPost α` is the type of a post-condition `Post x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂`, relating the ghost values, entry states, caller frames and return states of the two runs.
--   - `CallCT pl ex a n pre Pub Post`: for any stopping conditions with `StopCompat`, any `c₁ c₂` with `Entry2` at `a` and `ArgsEq n`, any ghost values related by `Pub` and any frames $F_1, F_2$ such that the memory of each $c_i$ satisfies the precondition for $x_i$, the library's data objects and $F_i$ (separately): if the runs from every two return states `f₁ f₂` (`Ret`) satisfying `Post` are observationally equivalent, then so are the runs from `c₁` and `c₂`. The continuation is the caller's code, so a caller's proof applies the contract at the call and continues from the returns.
--   - `ctCallOk f n pre Pub Post`: `f` is a symbol of the code block, and `CallCT` holds at its address under every placement and hook table with `EnvOk`. `ctPublicCallOk`: `f` is also one of the exports.
--
--   **Post-conditions.** `Returns pl R F f`: the memory of `f` satisfies `R ∗ lib.dataInit pl ∗ F`. Each post gives back, in each run, the memory the precondition owned, with the library's data objects in their initial state and the caller's frame: read-only bytes and inputs unchanged, written bytes of the stated lengths, contexts still selecting the ARMv8 code, the stack frame with any contents. It says which results agree in the two runs: the return value where a caller branches on it or computes with it, and the public bytes of a context. In the ghost values, as in `AesGcmDebianCt_Spec`, $ro$, $roK$, $roH$, $roV$, $roA$, $roB$ say whether a buffer is read-only and `io` is the buffer mode; `ioPost io inp out x y` (bundle `AesGcmDebian_Spec`) is the output holding `y` (at `inp` in place) with the input `x` unchanged.
--   - `memcmpPost`: both byte strings unchanged. The result, whether they are equal, is secret.
--   - `setKeyPost`: when the arguments are valid in both runs (`SetKeyArgsOk`), the key bytes unchanged, 244 bytes written at `key` with `KsOk` and the same round count in the two runs, the 16-byte frame. Nothing when they are not.
--   - `encryptPost` (`encryptRet` in each run): 16 bytes written at `out` (at `in` in place), the block and the key bytes unchanged.
--   - `ctr32Post frame` (`ctr32Ret`): `|x|` bytes written at `out`, the input, the key bytes and the counter block unchanged, the frame.
--   - `initV8Post`: 192 bytes written at `Htable`, `H` unchanged. `gmultPost`: 16 bytes written at `Xi`, the table unchanged. `ghashPost`: 16 bytes written at `Xi`, the table and the input unchanged.
--   - `bulkBack inp out xiP ivP keyP y xi' ivb' g`: the memory of a bulk call after it, the output holding `y`, `xi'` at `Xi`, `ivb'` at `ivec`, the input, the table at `Xi + 32` and the key bytes unchanged. `kernelPost` (`kernelRet`): `bulkBack` with the kernel's argument registers, `|x|` output bytes and 16 bytes each at `Xi` and `ivec`, and the 80-byte frame.
--   - `armv8GcmPost`: the same return value in the two runs; in each (`armv8GcmRet`) `bulkBack` with the wrapper's argument registers, the capability word unchanged, the 112-byte frame.
--   - `gcmInitPost`: the 448 context bytes, with `CtxOk` for the key at `key` and the same public context bytes (`ctxPubBytes`) in the two runs; the key bytes and the capability word unchanged; the 4144-byte frame.
--   - `gcmBytesPost frame` (`CRYPTO_gcm128_setiv`): the context (`gcmCtx`, the key bytes unchanged) with new bytes meeting `CtxOk` and the same public context bytes in the two runs; the input unchanged; the frame. `gcmAadPost`: the same return value in the two runs and `gcmBytesPost 64`.
--   - `gcmCryptPost frame` (`CRYPTO_gcm128_{en,de}crypt[_ctr32]`): the same return value in the two runs; the context with new bytes and the same public context bytes in the two runs; `|x|` bytes written at `out`, the input unchanged; the frame.
--   - `gcmFinishPost`: the context with new bytes and the same public context bytes in the two runs; the tag bytes unchanged when `tag` is nonzero and `len` $\le 16$; the 4176-byte frame. The result, the verdict, is secret.
--   - `gcmTagPost`: the context with new bytes and the same public context bytes in the two runs; `|t|` bytes written at `tag`; the 4224-byte frame.
--   - `provUpdatePost` (`generic_aes_gcm_cipher_update`): the same return value in the two runs; in each, the 88 parameter bytes unchanged (so with the same `enc` bit), the engine (`provEng`, so still `EngOk`) with the same public engine bytes in the two runs, `|x|` bytes written at `out` (at `in` in place) and the input unchanged (`ioPost`), the capability word unchanged, the 368-byte frame.
--   - The provider table (the goal):
--     - `provInitkeyPost` (`armv8_aes_gcm_initkey`): the same return value in the two runs; 88 parameter bytes with the `enc` bit and `taglen` as at entry, the engine (`provEng`, so `EngOk`) with the same public engine bytes (`engPubBytes`) in the two runs, the key bytes and the capability word unchanged, the 4176-byte frame.
--     - `provBytesPost frame` (`ossl_gcm_setiv`, `ossl_gcm_aad_update`): the same return value in the two runs; the engine with the same public engine bytes in the two runs, the IV or AAD unchanged, the frame.
--     - `finalTagBack pm ro tp t u` is the tag memory after `ossl_gcm_cipher_final`: 16 written bytes `u` at `tp` when the `enc` bit of `pm` is set; otherwise, when `tp` is nonzero and `taglen ≤ 16`, the received tag `t` unchanged; otherwise nothing. `provFinalPost`: 88 parameter bytes with the `enc` bit as at entry and `taglen` 16 when encrypting (`ossl_gcm_cipher_final` sets it to `GCM_TAG_MAX_SIZE`), unchanged when decrypting; the engine with the same public engine bytes in the two runs, `finalTagBack`, the 4256-byte frame; nothing about the return value, the verdict when decrypting.
--     - `oneShotBack pl c q eb' y u g` is the memory after `ossl_gcm_one_shot` in one run: 88 parameter bytes `q` with the `enc` bit as at entry and `taglen` 16 (`ossl_gcm_one_shot` sets it to `GCM_TAG_MAX_SIZE` and does not use its argument `tag_len`), `libctx` and `hw` at `ctx + 232` unchanged, the engine with bytes `eb'`, the AAD and the input unchanged, `y` at `out` (at `in` in place), 16 bytes `u` at `tag`, the capability word unchanged, the 4320-byte frame. `provOneShotPost`: `oneShotBack` in each run with the same public engine bytes in the two runs; nothing about the return value.
--
--   The return values made public are those the callers use: `generic_aes_gcm_cipher_update` (`cipher_aes_gcm_hw.c`, lines 61–124, sheet 13) tests the result of `CRYPTO_gcm128_encrypt`, `_decrypt` and the ctr32 variants and adds that of `armv8_aes_gcm_{en,de}crypt` to its pointers and to the message length; `ossl_gcm_one_shot` (`ciphercommon_gcm_hw.c`, sheet 9) tests the results of `ossl_gcm_aad_update` and the update. The callers of the table (the EVP layer, `ciphercommon_gcm.c`) branch on the results of `initkey` and `setiv`. The verdict of `finish` is not made public.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw.c lines 61-133 (generic_aes_gcm_cipher_update: the calls and what is done with their results), with the callers in crypto/modes/gcm128.c, providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc and ciphercommon_gcm_hw.c, and the threat class "same physical system side channel" of OpenSSL Security Policy, Threat Model (https://openssl-library.org/policies/general/security-policy/, fetched 2026-11-28)

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec

/-!
# Constant time at a call: relational contracts for Debian OpenSSL's AArch64 AES-GCM

The judgments of bundle `AesGcmDebianCt_Spec` (`ctInternalOk`, `ctPublicOk`) are
`Leakage.ct_subroutine_ok`: two runs from entry states that differ only in memory, observed until
they return. The judgments here are about two runs that are at a call of the function: the two
states agree on the program counter, the stack pointer, the link register `x30` and the `n`
argument registers `x0 … x(n-1)`, and may differ in every other register, the vector registers and
the flags. The two runs are followed past the return, into whatever the caller does next:
`CallCT` says that they are observationally equivalent (`Leakage.ObsEquiv`, for any two stopping
conditions that agree on states with equal program counter, stack pointer and status) as soon as
they are so from any two return states satisfying a post-condition `Post`.

A return state of a call entered at `c` (`Ret`) is at `c`'s link register with `c`'s stack
pointer, running, with the code loaded and `x19`–`x29` as in `c`. The post-condition of each
function gives back, in each run, the memory the precondition owned (read-only and input bytes
unchanged, written bytes of the same lengths, contexts still selecting the ARMv8 code, the stack
frame with any contents), the library's data objects and the caller's frame, and says which
results agree in the two runs: return values that callers branch on or compute with, and the
public bytes of a context.
-/

namespace AesGcmDebianCt

open Arm64 Arm64.Obj Leakage
open AesGcmDebian (leBytes bytesIn ioPost)

/-! ## The relational judgment -/

/-- Two stopping conditions agree on states with equal program counter, stack pointer and status. -/
def StopCompat (stop₁ stop₂ : State → Prop) : Prop :=
  ∀ s₁ s₂ : State, s₁.pc = s₂.pc → s₁.sp = s₂.sp → s₁.status = s₂.status → (stop₁ s₁ ↔ stop₂ s₂)

/-- The states `c₁`, `c₂` are both at address `a` (the entry of a function), running, with the code
of the placed library loaded, the same 16-byte-aligned stack pointer and the same link register. -/
structure Entry2 (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64)
    (c₁ c₂ : State) : Prop where
  pc₁ : c₁.pc = a
  pc₂ : c₂.pc = a
  run₁ : c₁.status = .Running
  run₂ : c₂.status = .Running
  code₁ : (lib.program pl ex).CodeLoaded c₁.mem
  code₂ : (lib.program pl ex).CodeLoaded c₂.mem
  sp : c₁.sp = c₂.sp
  al : (c₁.sp &&& 0b1111#64) = 0#64
  lr : c₁.regs.regs 30#5 = c₂.regs.regs 30#5

/-- The argument registers `x0 … x(n-1)` of `c₁` and `c₂` agree. -/
def ArgsEq (n : Nat) (c₁ c₂ : State) : Prop :=
  ∀ k : BitVec 5, k.toNat < n → c₁.regs.regs k = c₂.regs.regs k

/-- `f` is a return of the call entered at `c`: `f` is at `c`'s link register with `c`'s stack
pointer, running, with the code loaded, and `x19`–`x29` hold their values in `c`. -/
structure Ret (pl : Placement) (ex : String → Option (State → State)) (c f : State) : Prop where
  pc : f.pc = c.regs.regs 30#5
  sp : f.sp = c.sp
  run : f.status = .Running
  code : (lib.program pl ex).CodeLoaded f.mem
  kept : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f.regs.regs k = c.regs.regs k

/-- A post-condition of a call: `Post x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂` relates the two runs' ghost values
`x₁ x₂`, entry states `c₁ c₂`, caller frames `F₁ F₂` and return states `f₁ f₂`. -/
abbrev CallPost (α : Type) : Type :=
  α → α → State → State → SepProp → SepProp → State → State → Prop

/-- The function at address `a` is constant-time at a call, with `n` argument registers,
precondition `pre`, public-data relation `Pub` and post-condition `Post`: for any two stopping
conditions with `StopCompat`, any two states `c₁ c₂` at the entry (`Entry2`) with equal argument
registers, any ghost values `x₁ x₂` with `Pub x₁ x₂` and frames `F₁ F₂` with `cᵢ.mem ⊨ pre pl xᵢ cᵢ ∗
lib.dataInit pl ∗ Fᵢ`: if the runs from any two returns `f₁ f₂` (`Ret`) satisfying `Post` are
observationally equivalent, so are the runs from `c₁` and `c₂`. -/
def CallCT {α : Type} (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64)
    (n : Nat) (pre : Placement → α → State → SepProp) (Pub : α → α → Prop) (Post : CallPost α) :
    Prop :=
  ∀ stop₁ stop₂ : State → Prop, StopCompat stop₁ stop₂ →
  ∀ (c₁ c₂ : State) (x₁ x₂ : α) (F₁ F₂ : SepProp), Entry2 pl ex a c₁ c₂ → ArgsEq n c₁ c₂ →
    Pub x₁ x₂ →
    (c₁.mem ⊨ pre pl x₁ c₁ ∗ lib.dataInit pl ∗ F₁) →
    (c₂.mem ⊨ pre pl x₂ c₂ ∗ lib.dataInit pl ∗ F₂) →
    (∀ f₁ f₂, Ret pl ex c₁ f₁ → Ret pl ex c₂ f₂ → Post x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂ →
      ObsEquiv (lib.program pl ex) arity stop₁ stop₂ f₁ f₂) →
    ObsEquiv (lib.program pl ex) arity stop₁ stop₂ c₁ c₂

/-- A function of the library that need not be exported is constant-time at a call: `fnName` is a
symbol of the text block, and for every placement `pl` and hooks `externs` with `EnvOk pl externs`,
`CallCT` holds at the address of `fnName` with `n` argument registers, `pre`, `Pub` and `Post pl`. -/
def ctCallOk {α : Type} (fnName : String) (n : Nat) (pre : Placement → α → State → SepProp)
    (Pub : α → α → Prop) (Post : Placement → CallPost α) : Prop :=
  fnName ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst ∧
  ∀ pl : Placement, ∀ externs : String → Option (State → State), EnvOk pl externs →
    CallCT pl externs (lib.fnAddr pl fnName) n pre Pub (Post pl)

/-- `ctCallOk` for an exported function: `fnName` is also one of the library's exports. -/
def ctPublicCallOk {α : Type} (fnName : String) (n : Nat) (pre : Placement → α → State → SepProp)
    (Pub : α → α → Prop) (Post : Placement → CallPost α) : Prop :=
  fnName ∈ lib.exports ∧ ctCallOk fnName n pre Pub Post

/-- The return state `f`'s memory satisfies `R ∗ lib.dataInit pl ∗ F`: the bytes `R`, the library's
data objects in their initial state (`PlacedLib.dataInit`), and the caller's frame `F`. -/
def Returns (pl : Placement) (R F : SepProp) (f : State) : Prop :=
  f.mem ⊨ R ∗ lib.dataInit pl ∗ F

/-! ## `CRYPTO_memcmp` -/

/-- Both byte strings come back unchanged. The result is secret. -/
def memcmpPost (pl : Placement) : CallPost (Bool × Bool × List (BitVec 8) × List (BitVec 8))
  | (roA, roB, x, y), (roA', roB', x', y'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    Returns pl (bytesIn roA (c₁.readReg64 .x0) x ∗ bytesIn roB (c₁.readReg64 .x1) y) F₁ f₁ ∧
    Returns pl (bytesIn roA' (c₂.readReg64 .x0) x' ∗ bytesIn roB' (c₂.readReg64 .x1) y') F₂ f₂

/-! ## AES (`aesv8-armx`) -/

/-- With valid arguments (`SetKeyArgsOk`) in both runs: the key bytes come back unchanged, 244
schedule bytes are written at `key`, with `KsOk` and the same round count in the two runs, and the
stack frame comes back. -/
def setKeyPost (pl : Placement) : CallPost (Bool × List (BitVec 8) × List (BitVec 8))
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ =>
    SetKeyArgsOk c₁ → SetKeyArgsOk c₂ →
      ∃ ks₁ ks₂ : List (BitVec 8), KsOk ks₁ ∧ KsOk ks₂ ∧ roundsOf ks₁ = roundsOf ks₂ ∧
        Returns pl (bytesIn x₁.1 (c₁.readReg64 .x0) x₁.2.1 ∗ (c₁.readReg64 .x2 ↦ₛ ks₁) ∗
          stackFrame c₁ 16) F₁ f₁ ∧
        Returns pl (bytesIn x₂.1 (c₂.readReg64 .x0) x₂.2.1 ∗ (c₂.readReg64 .x2 ↦ₛ ks₂) ∗
          stackFrame c₂ 16) F₂ f₂

/-- The memory `aes_v8_encrypt` gives back in one run, ghost `(io, roK, ks, p, o)`: 16 bytes
written at `out` (`AesGcmDebian.ioPost`; in place, at `in`), the block and the key bytes unchanged. -/
def encryptRet (pl : Placement) :
    Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) → State → SepProp →
      State → Prop
  | (io, roK, ks, p, _), c, F, f =>
    ∃ y : List (BitVec 8), y.length = 16 ∧
      Returns pl (ioPost io (c.readReg64 .x0) (c.readReg64 .x1) p y ∗
        bytesIn roK (c.readReg64 .x2) ks) F f

/-- `aes_v8_encrypt`: `encryptRet` in both runs. -/
def encryptPost (pl : Placement) :
    CallPost (Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8))
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ => encryptRet pl x₁ c₁ F₁ f₁ ∧ encryptRet pl x₂ c₂ F₂ f₂

/-- The memory a counter-mode routine with a `frame`-byte stack frame gives back in one run, ghost
`(io, roK, roV, ks, x, o, ivb)`: `|x|` bytes written at `out` (in place, at `in`), the input, the
key bytes and the counter block unchanged, and the stack frame. -/
def ctr32Ret (frame : Nat) (pl : Placement) : Ctr32Ghost → State → SepProp → State → Prop
  | (io, roK, roV, ks, x, _, ivb), c, F, f =>
    ∃ y : List (BitVec 8), y.length = x.length ∧
      Returns pl (ioPost io (c.readReg64 .x0) (c.readReg64 .x1) x y ∗
        bytesIn roK (c.readReg64 .x3) ks ∗ bytesIn roV (c.readReg64 .x4) ivb ∗
        stackFrame c frame) F f

/-- `aes_v8_ctr32_encrypt_blocks[_unroll12_eor3]`: `ctr32Ret` in both runs. -/
def ctr32Post (frame : Nat) (pl : Placement) : CallPost Ctr32Ghost
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ => ctr32Ret frame pl x₁ c₁ F₁ f₁ ∧ ctr32Ret frame pl x₂ c₂ F₂ f₂

/-! ## GHASH (`ghashv8-armx`) -/

/-- `gcm_init_v8`, ghost `(ro, ht, h)`: in each run 192 bytes are written at `Htable` and `H`
comes back unchanged. -/
def initV8Post (pl : Placement) : CallPost (Bool × List (BitVec 8) × List (BitVec 8))
  | (ro, _, h), (ro', _, h'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    (∃ ht : List (BitVec 8), ht.length = 192 ∧
      Returns pl ((c₁.readReg64 .x0 ↦ₛ ht) ∗ bytesIn ro (c₁.readReg64 .x1) h) F₁ f₁) ∧
    (∃ ht : List (BitVec 8), ht.length = 192 ∧
      Returns pl ((c₂.readReg64 .x0 ↦ₛ ht) ∗ bytesIn ro' (c₂.readReg64 .x1) h') F₂ f₂)

/-- `gcm_gmult_v8`, ghost `(ro, xi, ht)`: in each run 16 bytes are written at `Xi` and the
`Htable` bytes come back unchanged. -/
def gmultPost (pl : Placement) : CallPost (Bool × List (BitVec 8) × List (BitVec 8))
  | (ro, _, ht), (ro', _, ht'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    (∃ xi : List (BitVec 8), xi.length = 16 ∧
      Returns pl ((c₁.readReg64 .x0 ↦ₛ xi) ∗ bytesIn ro (c₁.readReg64 .x1) ht) F₁ f₁) ∧
    (∃ xi : List (BitVec 8), xi.length = 16 ∧
      Returns pl ((c₂.readReg64 .x0 ↦ₛ xi) ∗ bytesIn ro' (c₂.readReg64 .x1) ht') F₂ f₂)

/-- `gcm_ghash_v8`, ghost `(roH, roI, xi, ht, m)`: in each run 16 bytes are written at `Xi`, the
`Htable` and input bytes come back unchanged. -/
def ghashPost (pl : Placement) :
    CallPost (Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8))
  | (roH, roI, _, ht, m), (roH', roI', _, ht', m'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    (∃ xi : List (BitVec 8), xi.length = 16 ∧
      Returns pl ((c₁.readReg64 .x0 ↦ₛ xi) ∗ bytesIn roH (c₁.readReg64 .x1) ht ∗
        bytesIn roI (c₁.readReg64 .x2) m) F₁ f₁) ∧
    (∃ xi : List (BitVec 8), xi.length = 16 ∧
      Returns pl ((c₂.readReg64 .x0 ↦ₛ xi) ∗ bytesIn roH' (c₂.readReg64 .x1) ht' ∗
        bytesIn roI' (c₂.readReg64 .x2) m') F₂ f₂)

/-! ## The fused kernels and their C dispatch -/

/-- The memory of a bulk GCM call after it, with input `inp`, output `out`, `Xi`, `ivec` and `key`
pointers, ghost `(io, roK, roH, ks, x, o, xi, ht, ivb)`: the output holding `y` (in place, at `inp`),
the input unchanged, `xi'` at `Xi`, the `Htable` bytes at `Xi + 32` unchanged, `ivb'` at `ivec` and
the key bytes unchanged. -/
def bulkBack (inp out xiP ivP keyP : BitVec 64) (y xi' ivb' : List (BitVec 8)) : BulkGhost → SepProp
  | (io, roK, roH, ks, x, _, _, ht, _) =>
    ioPost io inp out x y ∗ (xiP ↦ₛ xi') ∗ bytesIn roH (xiP + 32#64) ht ∗ (ivP ↦ₛ ivb') ∗
      bytesIn roK keyP ks

/-- What a kernel gives back in one run, ghost `g`: `bulkBack` with `|x|` output bytes, 16 bytes at
`Xi` and 16 at `ivec`, and the 80-byte stack frame. -/
def kernelRet (pl : Placement) (g : BulkGhost) (c : State) (F : SepProp) (f : State) : Prop :=
  ∃ y xi ivb : List (BitVec 8), y.length = g.input.length ∧ xi.length = 16 ∧ ivb.length = 16 ∧
    Returns pl (bulkBack (c.readReg64 .x0) (c.readReg64 .x2) (c.readReg64 .x3) (c.readReg64 .x4)
      (c.readReg64 .x5) y xi ivb g ∗ stackFrame c 80) F f

/-- `unroll8_eor3_aes_gcm_{enc,dec}_{128,192,256}_kernel`: `kernelRet` in both runs. -/
def kernelPost (pl : Placement) : CallPost BulkGhost
  | g₁, g₂, c₁, c₂, F₁, F₂, f₁, f₂ => kernelRet pl g₁ c₁ F₁ f₁ ∧ kernelRet pl g₂ c₂ F₂ f₂

/-- What `armv8_aes_gcm_{en,de}crypt` gives back in one run, ghost `(g, ca, cap)`: `bulkBack` (with
`in`, `out`, `Xi`, `ivec`, `key` in `x0`, `x1`, `x5`, `x4`, `x3`), the capability word unchanged and
the 112-byte stack frame. -/
def armv8GcmRet (pl : Placement) : BulkGhost × BitVec 64 × BitVec 32 → State → SepProp → State → Prop
  | (g, ca, cap), c, F, f =>
    ∃ y xi ivb : List (BitVec 8), y.length = g.input.length ∧ xi.length = 16 ∧ ivb.length = 16 ∧
      Returns pl (bulkBack (c.readReg64 .x0) (c.readReg64 .x1) (c.readReg64 .x5) (c.readReg64 .x4)
        (c.readReg64 .x3) y xi ivb g ∗ armcapRes pl ca cap ∗ stackFrame c 112) F f

/-- `armv8_aes_gcm_{en,de}crypt`: the same return value in both runs, and `armv8GcmRet` in each. -/
def armv8GcmPost (pl : Placement) : CallPost (BulkGhost × BitVec 64 × BitVec 32)
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ =>
    f₁.regs.regs 0#5 = f₂.regs.regs 0#5 ∧ armv8GcmRet pl x₁ c₁ F₁ f₁ ∧ armv8GcmRet pl x₂ c₂ F₂ f₂

/-! ## `gcm128.c` -/

/-- `CRYPTO_gcm128_init`, ghost `(roK, cb, ks, ca, cap)`: in each run the 448 context bytes come back
with `CtxOk` for the key at `key`, with the same public bytes in the two runs; the key bytes and
the capability word unchanged; the stack frame. -/
def gcmInitPost (pl : Placement) :
    CallPost (Bool × List (BitVec 8) × List (BitVec 8) × BitVec 64 × BitVec 32)
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ =>
    ∃ cb₁ cb₂ : List (BitVec 8),
      CtxOk pl (c₁.readReg64 .x1) cb₁ ∧ CtxOk pl (c₂.readReg64 .x1) cb₂ ∧
      ctxPubBytes cb₁ = ctxPubBytes cb₂ ∧
      Returns pl ((c₁.readReg64 .x0 ↦ₛ cb₁) ∗ bytesIn x₁.1 (c₁.readReg64 .x1) x₁.2.2.1 ∗
        armcapRes pl x₁.2.2.2.1 x₁.2.2.2.2 ∗ stackFrame c₁ 4144) F₁ f₁ ∧
      Returns pl ((c₂.readReg64 .x0 ↦ₛ cb₂) ∗ bytesIn x₂.1 (c₂.readReg64 .x1) x₂.2.2.1 ∗
        armcapRes pl x₂.2.2.2.1 x₂.2.2.2.2 ∗ stackFrame c₂ 4144) F₂ f₂

/-- `CRYPTO_gcm128_setiv` (and, with the return value, `_aad`) with a `frame`-byte stack frame,
ghost `((kp, cb, roK, ks), ro, a)`: in each run the context comes back (`gcmCtx`, the key bytes
unchanged) with new bytes meeting `CtxOk`, with the same public bytes in the two runs; the input
bytes unchanged; the stack frame. -/
def gcmBytesPost (frame : Nat) (pl : Placement) : CallPost (CtxGhost × Bool × List (BitVec 8))
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ =>
    ∃ cb₁ cb₂ : List (BitVec 8),
      CtxOk pl x₁.1.1 cb₁ ∧ CtxOk pl x₂.1.1 cb₂ ∧ ctxPubBytes cb₁ = ctxPubBytes cb₂ ∧
      Returns pl (gcmCtx pl (c₁.readReg64 .x0) (x₁.1.1, cb₁, x₁.1.2.2.1, x₁.1.2.2.2) ∗
        bytesIn x₁.2.1 (c₁.readReg64 .x1) x₁.2.2 ∗ stackFrame c₁ frame) F₁ f₁ ∧
      Returns pl (gcmCtx pl (c₂.readReg64 .x0) (x₂.1.1, cb₂, x₂.1.2.2.1, x₂.1.2.2.2) ∗
        bytesIn x₂.2.1 (c₂.readReg64 .x1) x₂.2.2 ∗ stackFrame c₂ frame) F₂ f₂

/-- `CRYPTO_gcm128_aad`: the same return value in both runs, and `gcmBytesPost` with its 64-byte
frame. -/
def gcmAadPost (pl : Placement) : CallPost (CtxGhost × Bool × List (BitVec 8))
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ =>
    f₁.regs.regs 0#5 = f₂.regs.regs 0#5 ∧ gcmBytesPost 64 pl x₁ x₂ c₁ c₂ F₁ F₂ f₁ f₂

/-- `CRYPTO_gcm128_{en,de}crypt[_ctr32]` with a `frame`-byte stack frame, ghost
`((kp, cb, roK, ks), io, x, o)`: the same return value in both runs; in each run the context comes
back (`gcmCtx`, the key bytes unchanged) with new bytes, with the same public bytes in the two runs;
`|x|` bytes written at `out` (in place, at `in`), the input unchanged; the stack frame. -/
def gcmCryptPost (frame : Nat) (pl : Placement) : CallPost CryptGhost
  | ((kp, _, roK, ks), io, x, _), ((kp', _, roK', ks'), io', x', _), c₁, c₂, F₁, F₂, f₁, f₂ =>
    f₁.regs.regs 0#5 = f₂.regs.regs 0#5 ∧
    ∃ cb₁ cb₂ y₁ y₂ : List (BitVec 8), ctxPubBytes cb₁ = ctxPubBytes cb₂ ∧
      y₁.length = x.length ∧ y₂.length = x'.length ∧
      Returns pl (gcmCtx pl (c₁.readReg64 .x0) (kp, cb₁, roK, ks) ∗
        ioPost io (c₁.readReg64 .x1) (c₁.readReg64 .x2) x y₁ ∗ stackFrame c₁ frame) F₁ f₁ ∧
      Returns pl (gcmCtx pl (c₂.readReg64 .x0) (kp', cb₂, roK', ks') ∗
        ioPost io' (c₂.readReg64 .x1) (c₂.readReg64 .x2) x' y₂ ∗ stackFrame c₂ frame) F₂ f₂

/-- `CRYPTO_gcm128_finish`, ghost `((kp, cb, roK, ks), ro, t)`: in each run the context comes back
(`gcmCtx`, the key bytes unchanged) with new bytes, with the same public bytes in the two runs;
when `tag` is nonzero and `len ≤ 16`, the tag bytes unchanged; the stack frame. The result is
secret. -/
def gcmFinishPost (pl : Placement) : CallPost (CtxGhost × Bool × List (BitVec 8))
  | ((kp, _, roK, ks), ro, t), ((kp', _, roK', ks'), ro', t'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    ∃ cb₁ cb₂ : List (BitVec 8), ctxPubBytes cb₁ = ctxPubBytes cb₂ ∧
      Returns pl (gcmCtx pl (c₁.readReg64 .x0) (kp, cb₁, roK, ks) ∗
        (if c₁.readReg64 .x1 ≠ 0 ∧ (c₁.readReg64 .x2).toNat ≤ 16 then
          bytesIn ro (c₁.readReg64 .x1) t else emp) ∗ stackFrame c₁ 4176) F₁ f₁ ∧
      Returns pl (gcmCtx pl (c₂.readReg64 .x0) (kp', cb₂, roK', ks') ∗
        (if c₂.readReg64 .x1 ≠ 0 ∧ (c₂.readReg64 .x2).toNat ≤ 16 then
          bytesIn ro' (c₂.readReg64 .x1) t' else emp) ∗ stackFrame c₂ 4176) F₂ f₂

/-- `CRYPTO_gcm128_tag`, ghost `((kp, cb, roK, ks), t)`: in each run the context comes back
(`gcmCtx`, the key bytes unchanged) with new bytes, with the same public bytes in the two runs;
`|t|` bytes written at `tag`; the stack frame. -/
def gcmTagPost (pl : Placement) : CallPost (CtxGhost × List (BitVec 8))
  | ((kp, _, roK, ks), t), ((kp', _, roK', ks'), t'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    ∃ cb₁ cb₂ u₁ u₂ : List (BitVec 8), ctxPubBytes cb₁ = ctxPubBytes cb₂ ∧
      u₁.length = t.length ∧ u₂.length = t'.length ∧
      Returns pl (gcmCtx pl (c₁.readReg64 .x0) (kp, cb₁, roK, ks) ∗ (c₁.readReg64 .x1 ↦ₛ u₁) ∗
        stackFrame c₁ 4224) F₁ f₁ ∧
      Returns pl (gcmCtx pl (c₂.readReg64 .x0) (kp', cb₂, roK', ks') ∗ (c₂.readReg64 .x1 ↦ₛ u₂) ∗
        stackFrame c₂ 4224) F₂ f₂

/-! ## The provider -/

/-- `generic_aes_gcm_cipher_update`, ghost `(pm, eb, io, x, o, ca, cap)`: the same return value in
both runs; in each run the 88 parameter bytes `pm` unchanged, the engine (`provEng`) with new bytes and
the same public engine bytes in the two runs, `|x|` bytes written at `out` (at `in` in place) and the
input unchanged (`AesGcmDebian.ioPost`), the capability word unchanged, and the stack frame. -/
def provUpdatePost (pl : Placement) : CallPost UpdateGhost
  | (pm, _, io, x, _, ca, cap), (pm', _, io', x', _, ca', cap'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    f₁.regs.regs 0#5 = f₂.regs.regs 0#5 ∧
    ∃ (eb₁ eb₂ y₁ y₂ : List (BitVec 8)),
      y₁.length = x.length ∧ y₂.length = x'.length ∧ engPubBytes eb₁ = engPubBytes eb₂ ∧
      Returns pl ((c₁.readReg64 .x0 ↦ₛ pm) ∗ provEng pl (c₁.readReg64 .x0) eb₁ ∗
        ioPost io (c₁.readReg64 .x1) (c₁.readReg64 .x3) x y₁ ∗
        armcapRes pl ca cap ∗ stackFrame c₁ 368) F₁ f₁ ∧
      Returns pl ((c₂.readReg64 .x0 ↦ₛ pm') ∗ provEng pl (c₂.readReg64 .x0) eb₂ ∗
        ioPost io' (c₂.readReg64 .x1) (c₂.readReg64 .x3) x' y₂ ∗
        armcapRes pl ca' cap' ∗ stackFrame c₂ 368) F₂ f₂

/-! ## The provider table (the goal) -/

/-- `armv8_aes_gcm_initkey`, ghost `(pm, eb, ro, key, ca, cap)`: the same return value in both runs;
in each run 88 parameter bytes come back with the `enc` bit and `taglen` as at entry, the engine
(`provEng`, so `EngOk`) with new bytes and the same public engine bytes in the two runs, the key
bytes and the capability word unchanged, and the stack frame. -/
def provInitkeyPost (pl : Placement) :
    CallPost (List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 64 × BitVec 32)
  | (pm, _, ro, key, ca, cap), (pm', _, ro', key', ca', cap'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    f₁.regs.regs 0#5 = f₂.regs.regs 0#5 ∧
    ∃ q₁ q₂ eb₁ eb₂ : List (BitVec 8),
      q₁.length = 88 ∧ q₂.length = 88 ∧ encBit q₁ = encBit pm ∧ encBit q₂ = encBit pm' ∧
      taglenOf q₁ = taglenOf pm ∧ taglenOf q₂ = taglenOf pm' ∧ engPubBytes eb₁ = engPubBytes eb₂ ∧
      Returns pl ((c₁.readReg64 .x0 ↦ₛ q₁) ∗ provEng pl (c₁.readReg64 .x0) eb₁ ∗
        bytesIn ro (c₁.readReg64 .x1) key ∗ armcapRes pl ca cap ∗ stackFrame c₁ 4176) F₁ f₁ ∧
      Returns pl ((c₂.readReg64 .x0 ↦ₛ q₂) ∗ provEng pl (c₂.readReg64 .x0) eb₂ ∗
        bytesIn ro' (c₂.readReg64 .x1) key' ∗ armcapRes pl ca' cap' ∗ stackFrame c₂ 4176) F₂ f₂

/-- `ossl_gcm_setiv` and `ossl_gcm_aad_update` with a `frame`-byte stack frame, ghost `(eb, ro, a)`:
the same return value in both runs; in each run the engine (`provEng`) with new bytes and the same
public engine bytes in the two runs, the input bytes unchanged, and the stack frame. -/
def provBytesPost (frame : Nat) (pl : Placement) : CallPost (List (BitVec 8) × Bool × List (BitVec 8))
  | (_, ro, a), (_, ro', a'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    f₁.regs.regs 0#5 = f₂.regs.regs 0#5 ∧
    ∃ eb₁ eb₂ : List (BitVec 8), engPubBytes eb₁ = engPubBytes eb₂ ∧
      Returns pl (provEng pl (c₁.readReg64 .x0) eb₁ ∗ bytesIn ro (c₁.readReg64 .x1) a ∗
        stackFrame c₁ frame) F₁ f₁ ∧
      Returns pl (provEng pl (c₂.readReg64 .x0) eb₂ ∗ bytesIn ro' (c₂.readReg64 .x1) a' ∗
        stackFrame c₂ frame) F₂ f₂

/-- The tag memory of `ossl_gcm_cipher_final` after the call, for parameter bytes `pm`, tag pointer
`tp` and tag bytes `t` at entry: when the `enc` bit is set, 16 bytes `u` written at `tp`; otherwise,
when `tp` is nonzero and `taglen ≤ 16`, the tag bytes unchanged (by `ro`); otherwise nothing. -/
def finalTagBack (pm : List (BitVec 8)) (ro : Bool) (tp : BitVec 64) (t u : List (BitVec 8)) : SepProp :=
  if encBit pm then tp ↦ₛ u
  else if tp ≠ 0 ∧ taglenOf pm ≤ 16 then bytesIn ro tp t
  else emp

/-- `ossl_gcm_cipher_final`, ghost `(pm, eb, ro, t)`: in each run 88 parameter bytes with the `enc`
bit as at entry and `taglen` 16 when encrypting (the function sets it to `GCM_TAG_MAX_SIZE`), as at
entry when decrypting; the engine (`provEng`) with new bytes and the same public engine bytes in the
two runs; the tag memory (`finalTagBack`, 16 written bytes when encrypting); the stack frame. The
result (the verdict when decrypting) is secret. -/
def provFinalPost (pl : Placement) :
    CallPost (List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8))
  | (pm, _, ro, t), (pm', _, ro', t'), c₁, c₂, F₁, F₂, f₁, f₂ =>
    ∃ q₁ q₂ eb₁ eb₂ u₁ u₂ : List (BitVec 8), engPubBytes eb₁ = engPubBytes eb₂ ∧
      q₁.length = 88 ∧ q₂.length = 88 ∧ encBit q₁ = encBit pm ∧ encBit q₂ = encBit pm' ∧
      taglenOf q₁ = (if encBit pm then 16 else taglenOf pm) ∧
      taglenOf q₂ = (if encBit pm' then 16 else taglenOf pm') ∧
      u₁.length = 16 ∧ u₂.length = 16 ∧
      Returns pl ((c₁.readReg64 .x0 ↦ₛ q₁) ∗ provEng pl (c₁.readReg64 .x0) eb₁ ∗
        finalTagBack pm ro (c₁.readReg64 .x1) t u₁ ∗ stackFrame c₁ 4256) F₁ f₁ ∧
      Returns pl ((c₂.readReg64 .x0 ↦ₛ q₂) ∗ provEng pl (c₂.readReg64 .x0) eb₂ ∗
        finalTagBack pm' ro' (c₂.readReg64 .x1) t' u₂ ∗ stackFrame c₂ 4256) F₂ f₂

/-- What `ossl_gcm_one_shot` gives back in one run, ghost `(pm, lc, eb, ro, a, io, x, o, t, ca, cap)`,
with new parameter bytes `q`, engine bytes `eb'`, output `y` and tag bytes `u`: the parameter bytes
`q` (88, the `enc` bit as at entry, `taglen` 16: the function sets `taglen` to `GCM_TAG_MAX_SIZE`
and ignores its argument `tag_len`), `lc ++ hw` at `ctx + 232`
unchanged, the engine (`provEng`), the AAD and the input unchanged, `y` at `out` (at `in` in place),
`u` at `tag`, the capability word unchanged, and the stack frame. -/
def oneShotBack (pl : Placement) (c : State) (q eb' y u : List (BitVec 8)) : OneShotGhost → SepProp
  | (pm, lc, _, ro, a, io, x, _, _, ca, cap) =>
    ⌜q.length = 88 ∧ encBit q = encBit pm ∧ taglenOf q = 16 ∧ y.length = x.length ∧
        u.length = 16⌝ ∗
      (c.readReg64 .x0 ↦ₛ q) ∗ ((c.readReg64 .x0 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl))) ∗
      provEng pl (c.readReg64 .x0) eb' ∗ bytesIn ro (c.readReg64 .x1) a ∗
      ioPost io (c.readReg64 .x3) (c.readReg64 .x5) x y ∗ (c.readReg64 .x6 ↦ₛ u) ∗
      armcapRes pl ca cap ∗ stackFrame c 4320

/-- `ossl_gcm_one_shot`: in each run `oneShotBack`, with the same public engine bytes in the two runs.
The result (the verdict when decrypting) is secret. -/
def provOneShotPost (pl : Placement) : CallPost OneShotGhost
  | x₁, x₂, c₁, c₂, F₁, F₂, f₁, f₂ =>
    ∃ q₁ q₂ eb₁ eb₂ y₁ y₂ u₁ u₂ : List (BitVec 8), engPubBytes eb₁ = engPubBytes eb₂ ∧
      Returns pl (oneShotBack pl c₁ q₁ eb₁ y₁ u₁ x₁) F₁ f₁ ∧
      Returns pl (oneShotBack pl c₂ q₂ eb₂ y₂ u₂ x₂) F₂ f₂

end AesGcmDebianCt


