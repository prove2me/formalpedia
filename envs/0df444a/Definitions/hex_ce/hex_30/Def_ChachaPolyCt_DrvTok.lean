-- Prove2me | Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
-- name    : ChachaPolyCt_DrvTok
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T16:16:09.478031+00:00
-- url     : https://prove2.me/theorems/ce300dd5-8110-508a-ae1a-5e2f204ef064
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M17 by command — one driver token from a command's entry
-- statement:
--   Definitions for proving milestone M17 of the BoringSSL ChaCha20-Poly1305 constant-time mission (`ChachaPolyCt.drvOk_of_families`, which states `DrvOk`: one token of the driver's loop runs in constant time) one command at a time.
--
--   The driver's `main` compares each token with the command literals (`strncmp`/`strcmp`) and jumps to the matching command's code. The definitions here describe that point:
--
--   - `Code m`: the code segment (file offsets below `0xe000`, mapped read-execute at `0x1001000`) as memory `m` holds it; `Good S`: both runs hold it, are running, and have `PSTATE.DIT` set.
--   - `TReach k St S Q`: lockstep runs. `S false` and `S true` each run under `kernelProgram k` to the first state where its stop `St b` holds, with constant-time equivalent effect traces, reaching a pair that satisfies `Q`.
--   - `tokStr p`, `tokAddr p`: the token's string (cut at its first zero byte) and its address `argv[i]`; `slot p`: the 8 bytes of `main`'s frame at `sp + 0x70` (the loop index's slot).
--   - `CallInv p s₀ S R`: what holds of a pair `S` reached inside the token from its entry pair `s₀`. Both runs are good, have the image loaded, sit at `main`'s stack pointer and satisfy `EnvOk`. Memory has changed only in the scratch stack and the bytes `R`, with permissions and VM metadata unchanged. The OS state and thread pointer are unchanged, and the two runs are low-equivalent for `drvSec p false`.
--   - `DAt p s₀ R pc U`: `CallInv`, both runs at `pc`, the callee-saved registers `x19`–`x29` as at entry except `x27`, which holds `tokAddr p`.
--   - `TokEntry` and `TokGoal`: `DrvOk`'s admissible entry pairs and its conclusion, unfolded from `CtRun` for the token's two runs.
--   - `Pre p n lit`: the token's first `n` bytes, counting its terminator, are the literal's.
--   - `Cmd k H E C env p s T M`: the token's contract from the instruction `T`, given the dispatch's match `M`. Every pair in `DAt p s (slot p) T` runs in lockstep to the token's stop (`TokStop`) and reaches `TokGoal`. `CmdS` is the same with the loop index also stored in its slot, which holds for the commands the dispatch reaches after its `stur` at `0x10018bc`.
--   - `litNew` … `litClear`: the command literals as byte lists.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), main's token loop, command by command (a step of the proof of ChachaPolyCt.drvOk_of_families)

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver

/-!
# One driver token, command by command

Definitions for stating `DrvOk`'s token run (milestone M17, `ChachaPolyCt.drvOk_of_families`)
one command at a time. `main`'s dispatch compares the token with the command literals and jumps
to the matching command's first instruction; `Cmd` is the token's contract from there: two
low-equivalent runs, both at that instruction with `main`'s frame as at the token's entry, run
in lockstep to the token's stop with constant-time equivalent traces and reach `DrvOk`'s
post-state.
-/

open Arm64 ChachaPolyCt

namespace ChachaPolyCt.DrvTok

/-- The code segment (file offsets `0` to `0xe000`, mapped at `0x1001000`, read-execute) as the
memory `m` holds it. -/
def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

/-- Both runs hold the code segment, are running, and have `PSTATE.DIT` set. -/
def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

/-- Lockstep runs: `S false` and `S true` each run under `kernelProgram k` to the first state
where its stop `St b` holds, with constant-time equivalent effect traces, to a pair satisfying
`Q`. -/
def TReach (k : State → State) (St : Bool → State → Prop) (S : Bool → State)
    (Q : (Bool → State) → Prop) : Prop :=
  ∃ (tr : Bool → List Effect) (S' : Bool → State),
    (∀ b, RunTo (kernelProgram k) (St b) (S b) (S' b) (tr b)) ∧
    ctTraceEquiv (tr false) (tr true) ∧ Q S'

/-- The token's string (its bytes up to the first zero byte). -/
def tokStr (p : DrvArgs) : Bytes := p.tok.takeWhile (· ≠ 0#8)

/-- The token's address (`argv[i]`). -/
def tokAddr (p : DrvArgs) : BitVec 64 := (p.argp[p.i - 1]?).getD 0#64

/-- The 8-byte local of `main` at `sp + 0x70` (the loop index's slot). -/
def slot (p : DrvArgs) (a : BitVec 64) : Prop := InRange (p.sp + 0x70#64) 8 a

/-- The pair `S` reached from the token's entry pair `s₀`: both runs good, image loaded, at
`main`'s stack pointer, in the shared environment; memory changed since `s₀` only in the scratch
stack and the bytes `R`, permissions and VM metadata unchanged; operating-system state and thread
pointer unchanged; the two runs low-equivalent for the token's secrets. -/
structure CallInv (p : DrvArgs) (s₀ S : Bool → State) (R : BitVec 64 → Prop) : Prop where
  good : Good S
  il : ∀ b, ImageLoaded (S b)
  sp : ∀ b, (S b).sp = p.sp
  envok : ∀ b, EnvOk (S b)
  fr : ∀ b, MemFrame (fun a => DrvScratch p a ∨ R a) (s₀ b) (S b)
  pv : ∀ b a, (S b).mem.perm a = (s₀ b).mem.perm a ∧ (S b).mem.vmMeta a = (s₀ b).mem.vmMeta a
  os : ∀ b, (S b).os = (s₀ b).os
  tp : ∀ b, (S b).tpidrEl0 = (s₀ b).tpidrEl0
  low : LowEq (drvSec p false) (S false) (S true)

/-- The dispatch's invariant at `pc`: `CallInv`, both runs at `pc`, the callee-saved registers
`x19`–`x29` as at the token's entry except `x27`, which holds the token's address. -/
structure DAt (p : DrvArgs) (s₀ : Bool → State) (R : BitVec 64 → Prop) (pc : BitVec 64)
    (U : Bool → State) : Prop where
  inv : CallInv p s₀ U R
  pc : ∀ b, (U b).pc = pc
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
    (U b).regs.read i = (s₀ b).regs.read i
  x27 : ∀ b, (U b).regs.read 27#5 = tokAddr p

/-- `DrvOk`'s conclusion for the token's runs from the entry pair `s`: both final states have
the image loaded, and for some public result `w` they are low-equivalent for `drvSecOut w` and each
satisfies `TokPost` from its entry state. -/
def TokGoal (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s S' : Bool → State) : Prop :=
  ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
  ∃ w, LowEq (drvSecOut w (S' false)) (S' false) (S' true) ∧
    TokPost H E C env p w (s false) (S' false) ∧ TokPost H E C env p w (s true) (S' true)

/-- `DrvOk`'s admissible entry pairs: both at the loop head, running, image loaded, not yet
stopped, satisfying `TokPre`, and low-equivalent for the token's secrets. -/
def TokEntry (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) : Prop :=
  (∀ b, (s b).pc = loopHead) ∧ (∀ b, (s b).status = .Running) ∧ (∀ b, ImageLoaded (s b)) ∧
  (∀ b, ¬ TokStop (s b) (s b)) ∧ (∀ b, TokPre H E C env p (s b)) ∧
  LowEq (drvSec p false) (s false) (s true)

/-- The token's first `n` bytes, counting its terminating zero, are the literal's (what
`strncmp(tok, lit, n) == 0` tests). -/
def Pre (p : DrvArgs) (n : Nat) (lit : Bytes) : Prop :=
  (tokStr p ++ [0#8]).take n = (lit ++ [0#8]).take n

/-- The token's contract from a command's first instruction `T`, given the dispatch's match `M`:
every pair `V` in the dispatch's invariant at `T` (with `main`'s loop-index slot possibly
written) runs in lockstep to the token's stop and reaches `TokGoal`. -/
def Cmd (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (T : BitVec 64) (M : Prop) : Prop :=
  ∀ V : Bool → State, DAt p s (slot p) T V → M →
    TReach k (fun b => TokStop (s b)) V (TokGoal H E C env p s)

/-- `Cmd` for the commands entered after the dispatch has stored the loop index `i` in its slot
(`stur x24, [x29, #-0x30]` at `0x10018bc`): the pair `V` also holds `i` at `sp + 0x70`. -/
def CmdS (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (T : BitVec 64) (M : Prop) : Prop :=
  ∀ V : Bool → State, DAt p s (slot p) T V →
    (∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) → M →
    TReach k (fun b => TokStop (s b)) V (TokGoal H E C env p s)

/-- The literal `"new:"`. -/
def litNew : Bytes := [0x6e#8, 0x65#8, 0x77#8, 0x3a#8]
/-- The literal `"init:"`. -/
def litInit : Bytes := [0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x3a#8]
/-- The literal `"initd:"`. -/
def litInitd : Bytes := [0x69#8, 0x6e#8, 0x69#8, 0x74#8, 0x64#8, 0x3a#8]
/-- The literal `"seal:"`. -/
def litSeal : Bytes := [0x73#8, 0x65#8, 0x61#8, 0x6c#8, 0x3a#8]
/-- The literal `"open:"`. -/
def litOpen : Bytes := [0x6f#8, 0x70#8, 0x65#8, 0x6e#8, 0x3a#8]
/-- The literal `"scatter:"`. -/
def litScatter : Bytes := [0x73#8, 0x63#8, 0x61#8, 0x74#8, 0x74#8, 0x65#8, 0x72#8, 0x3a#8]
/-- The literal `"gather:"`. -/
def litGather : Bytes := [0x67#8, 0x61#8, 0x74#8, 0x68#8, 0x65#8, 0x72#8, 0x3a#8]
/-- The literal `"sealv:"`. -/
def litSealv : Bytes := [0x73#8, 0x65#8, 0x61#8, 0x6c#8, 0x76#8, 0x3a#8]
/-- The literal `"openv:"`. -/
def litOpenv : Bytes := [0x6f#8, 0x70#8, 0x65#8, 0x6e#8, 0x76#8, 0x3a#8]
/-- The literal `"openvd:"`. -/
def litOpenvd : Bytes := [0x6f#8, 0x70#8, 0x65#8, 0x6e#8, 0x76#8, 0x64#8, 0x3a#8]
/-- The literal `"zero:"`. -/
def litZero : Bytes := [0x7a#8, 0x65#8, 0x72#8, 0x6f#8, 0x3a#8]
/-- The literal `"free:"`. -/
def litFree : Bytes := [0x66#8, 0x72#8, 0x65#8, 0x65#8, 0x3a#8]
/-- The literal `"aead:"`. -/
def litAead : Bytes := [0x61#8, 0x65#8, 0x61#8, 0x64#8, 0x3a#8]
/-- The literal `"getiv:"`. -/
def litGetiv : Bytes := [0x67#8, 0x65#8, 0x74#8, 0x69#8, 0x76#8, 0x3a#8]
/-- The literal `"taglen:"`. -/
def litTaglen : Bytes := [0x74#8, 0x61#8, 0x67#8, 0x6c#8, 0x65#8, 0x6e#8, 0x3a#8]
/-- The literal `"query:"`. -/
def litQuery : Bytes := [0x71#8, 0x75#8, 0x65#8, 0x72#8, 0x79#8, 0x3a#8]
/-- The literal `"err"`. -/
def litErr : Bytes := [0x65#8, 0x72#8, 0x72#8]
/-- The literal `"clear"`. -/
def litClear : Bytes := [0x63#8, 0x6c#8, 0x65#8, 0x61#8, 0x72#8]

end ChachaPolyCt.DrvTok


