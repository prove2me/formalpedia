-- Prove2me | Definitions.hex_71.hex_49.Def_DynApproxIdx_Main_NativeStickyRejection
-- name    : DynApproxIdx_Main_NativeStickyRejection
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:56:27.740915+00:00
-- url     : https://prove2.me/theorems/7149619c-95c7-55ff-bf93-148d1691139d
-- title:
--   Record a sample rejection in the fixed-scale header
-- statement:
--   The native guard sets the physical flag when a measured population exceeds one. A zero flag after a sequence means its initial value was zero and every tested population passed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeStickyRejection
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRejectedHardQuery (flagCell)

def setRejected := Cmd.store (.lit flagCell) 1
def program (population : ℕ) := Cmd.ifLt 1 (reg population) setRejected .skip
def state (old : Bool) (n : ℕ) := old || decide (1 < n)
def after (old : Bool) (xs : List ℕ) := xs.foldl state old

def Spec : Prop :=
  (∀ (R r n : ℕ) (old : Bool) (s : NatState),r<64 → flagCell<R → n<R →
    s.mem r=n → s.mem flagCell=(if old then 1 else 0) →
    ∃ (cost : ℕ) (d : NatState),cost≤2 ∧ BEval R (program r) s cost d ∧
      d.mem flagCell=(if state old n then 1 else 0) ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,j≠flagCell → d.mem j=s.mem j)) ∧
  (∀ (old : Bool) (xs : List ℕ),after old xs=false ↔ old=false ∧ ∀n∈xs,n≤1) ∧
  ∀r,r<64→(program r).room
end DynApproxIdx.Main.NativeStickyRejection


