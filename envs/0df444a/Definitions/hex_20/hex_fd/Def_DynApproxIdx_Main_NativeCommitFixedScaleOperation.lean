-- Prove2me | Definitions.hex_20.hex_fd.Def_DynApproxIdx_Main_NativeCommitFixedScaleOperation
-- name    : DynApproxIdx_Main_NativeCommitFixedScaleOperation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:47:30.939955+00:00
-- url     : https://prove2.me/theorems/20fd437f-37b1-5338-a7bd-ea3c233a3b35
-- title:
--   Commit one completed fixed-scale operation on the word RAM
-- statement:
--   The native routine increments the physical completed-operation counter and jumps to the blocked read for the next operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d9.hex_6e.Def_DynApproxIdx_Main_FixedScaleOperationDispatch

namespace DynApproxIdx.Main.NativeCommitFixedScaleOperation
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (increment)
open FixedScaleController (header)

def code (pc next : ℕ) : Program := increment.emit.code pc++[.jmp next]
def allowance := increment.emit.size+3
def cell := header+2

def Spec : Prop :=
  ∀ (σ w j pc next : ℕ) (R : Program) (η : ℕ→BitVec w) (c : Config w) (s : NatState),
    128 ≤ cell → cell<cap σ → j+1<cap σ → 8*(increment.degree+1)*Nat.clog 2 (σ+3)≤w →
    c.pc=pc → At R pc (code pc next) → R[next]?=some (.read 0) →
    Matches s (view c) → s.input=[] → s.mem cell=j →
    ∃ (t : ℕ),t≤allowance ∧ let d:=run R η c t
      d.pc=next ∧ IsCompleted R d ∧ complete R η c=some d ∧ time R η c=(t : ℕ∞) ∧
      (d.mem cell).toNat=j+1 ∧ d.input=[] ∧ d.output=c.output ∧
      (∀i,Outside 64 i → i≠cell → d.mem i=c.mem i) ∧
      (∀i<t,¬IsCompleted R (run R η c i)) ∧
      ∀i≤t,(run R η c i).coinPos=c.coinPos ∧ usedCells (run R η c i)≤usedCells c+(allowance : ℕ)
end DynApproxIdx.Main.NativeCommitFixedScaleOperation


