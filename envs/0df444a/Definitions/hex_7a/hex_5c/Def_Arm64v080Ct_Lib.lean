-- Prove2me | Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
-- name    : Arm64v080Ct_Lib
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T20:31:42.53618+00:00
-- url     : https://prove2.me/theorems/7a5c8479-aeca-5398-a15c-9ebaead357bc
-- title:
--   Shared proof vocabulary for the relational constant-time contracts on AArch64 (lockstep runs, clean traces, code in memory, memory ranges)
-- statement:
--   Definitions that proofs of the two-run constant-time contracts of bundle `Arm64v080Ct_Contract` (`CtRun`, `CtCallOut`) share, for any program and any executable. Nothing here names a particular binary. The lemmas about these definitions are published as separate theorems in namespace `Arm64Ct`.
--
--   - `Clean tr`: every effect of the trace `tr` is left unchanged by the constant-time projection `ctEffect?` (so `tr` has no `varTime` event, and the data of every `write` system call in it is all zero bytes).
--   - `TReach prog St S Q`, for a pair of states `S false`, `S true`: each runs under `prog` (`RunTo`) to the first state where its stop `St b` holds, the two effect traces are constant-time equivalent (`ctTraceEquiv`), and the pair of final states satisfies `Q`. This is lockstep execution of the two runs of a relational contract.
--   - `CodeAt m base code len`: the `len` bytes from `base` are mapped read-execute, not writable (permission `⟨true, false, true⟩`), and hold `code 0, …, code (len − 1)`. `codeWord code o` is the little-endian 32-bit word of the bytes `code o, …, code (o + 3)`.
--   - `GoodAt base code len S`: both states of the pair hold that code, are running, and have `PSTATE.DIT` set.
--   - `NStop Outer t u`: the stop of a call entered at `t`, as `StaysNested` uses it: the call returned (`CallStop t u`), or the stack pointer of `u` is above that of `t`, or `u` runs code in `Outer`. `OuterStop Outer St sp₀`: every running state where `St` holds runs code in `Outer` or has its stack pointer above `sp₀`.
--   - `RwN m a n`: the `n` bytes from `a` are each `IsRw` (mapped readable and writable, not lazy-free). `Off x a n`: the address `x` is not among the `n` bytes from `a`, counting modulo $2^{64}$ (`n ≤ (x − a).toNat`). `Apart x k a n`: none of the `k` bytes from `x` is among the `n` bytes from `a`.
--   - `Wrote A m m'`: `m'` has the same permissions and VM metadata as `m` everywhere, and the same byte at every address outside `A`.
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), shared proof vocabulary for proofs of the contracts (lockstep execution, clean traces, code in memory, memory ranges); ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

/-!
# Proof vocabulary for the relational constant-time contracts

Definitions that proofs of `Def_Arm64v080Ct_Contract`'s contracts share, for any program and any
executable: lockstep execution of two runs to a stop (`TReach`), traces whose events are all kept
by the constant-time projection (`Clean`), code bytes in memory (`CodeAt`, `codeWord`), the stop
of a nested call (`NStop`), and memory ranges (`RwN`, `Off`, `Apart`, `Wrote`). The lemmas about
them are published as separate theorems.
-/

namespace Arm64Ct

open Arm64

/-- Every effect of `tr` is kept unchanged by the constant-time projection (`ctEffect?`), so `tr`
is constant-time equivalent to itself. -/
def Clean (tr : List Effect) : Prop :=
  ∀ e ∈ tr, ctEffect? e = some e

/-- Lockstep reachability of two runs: `S false` and `S true` each run under `prog` to the first
state where its stop `St b` holds, with constant-time equivalent effect traces, to a pair of
states satisfying `Q`. -/
def TReach (prog : Program) (St : Bool → State → Prop) (S : Bool → State)
    (Q : (Bool → State) → Prop) : Prop :=
  ∃ (tr : Bool → List Effect) (S' : Bool → State),
    (∀ b, RunTo prog (St b) (S b) (S' b) (tr b)) ∧
    ctTraceEquiv (tr false) (tr true) ∧ Q S'

/-- The `len` bytes at `base` are mapped read-execute (not writable) and hold `code 0`, …,
`code (len - 1)`. -/
def CodeAt (m : Memory) (base : BitVec 64) (code : Nat → BitVec 8) (len : Nat) : Prop :=
  ∀ i, i < len → m.perm (base + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (base + BitVec.ofNat 64 i) = code i

/-- The little-endian 32-bit instruction word at offset `o` of `code`. -/
def codeWord (code : Nat → BitVec 8) (o : Nat) : BitVec 32 :=
  code (o + 3) ++ code (o + 2) ++ code (o + 1) ++ code o

/-- Both runs hold the code, are running, and have `PSTATE.DIT` set. -/
def GoodAt (base : BitVec 64) (code : Nat → BitVec 8) (len : Nat) (S : Bool → State) : Prop :=
  ∀ b, CodeAt (S b).mem base code len ∧ (S b).status = .Running ∧ (S b).dit = true

/-- The stop of `StaysNested Outer` for a call entered at `t`: the call's return (`CallStop`), the
stack pointer above the entry one, or code in `Outer`. -/
def NStop (Outer : BitVec 64 → Prop) (t u : State) : Prop :=
  CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ Outer u.pc

/-- Every running state where `St` holds runs code in `Outer` or has its stack pointer above
`sp₀`: no state of a call entered with stack pointer `sp₀` that stays nested meets `St`. -/
def OuterStop (Outer : BitVec 64 → Prop) (St : State → Prop) (sp₀ : BitVec 64) : Prop :=
  ∀ u, St u → u.status = .Running → Outer u.pc ∨ sp₀.toNat < u.sp.toNat

/-- The `n` bytes from `a` are mapped readable and writable and not lazy-free. -/
def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

/-- `x` is not in the `n` bytes from `a` (counting addresses modulo `2^64`). -/
def Off (x a : BitVec 64) (n : Nat) : Prop :=
  n ≤ (x - a).toNat

/-- None of the `k` bytes from `x` is in the `n` bytes from `a`. -/
def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

/-- `m'` differs from `m` only in the bytes of `A`: permissions and VM metadata are unchanged
everywhere, and every byte outside `A` is unchanged. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x

end Arm64Ct


