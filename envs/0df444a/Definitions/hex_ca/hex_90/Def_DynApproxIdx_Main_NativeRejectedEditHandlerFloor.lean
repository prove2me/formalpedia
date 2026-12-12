-- Prove2me | Definitions.hex_ca.hex_90.Def_DynApproxIdx_Main_NativeRejectedEditHandlerFloor
-- name    : DynApproxIdx_Main_NativeRejectedEditHandlerFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:26:13.714276+00:00
-- url     : https://prove2.me/theorems/ca9043ff-8343-59ba-83e2-45a9da2e5c51
-- title:
--   Rejected update gate preserves the fallback cursor floor
-- statement:
--   The rejected-update gate selects the fallback edit, executes it, and commits the operation. The resulting handler carries the monotone cursor floor through this complete control-flow segment along with its correctness and resource guarantees.
-- source:
--   The dispatcher gate, linked rejected-edit handler, and cursor-monotonicity contracts of their raw edit components.

import Definitions.hex_20.hex_a1.Def_DynApproxIdx_Main_NativeRejectedEditHandler

namespace DynApproxIdx.Main.NativeRejectedEditHandlerFloor
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table)
open NativeLetterIngress (Edit allocated)
open SignatureArena (spliceWords encode)
open NativeRawBaseEditMeaning (replacement)
open NativeRawBaseEdit (ResultImage)
open NativeFallbackEditFrame (base)
open NativeNumericFormation (wordsAt)
open FixedScaleController (header directory observe)
open NativeRejectedHardQuery (flagCell commitCell gateTime)
open FixedScaleDispatch (Domain)

abbrev budget := NativeRejectedEditHandler.budget

/-- The rejected-update handler preserves the fallback heap cursor floor through gate selection
and the final operation-counter commit. -/
def Spec : Prop :=
  ∀ (σ w prob arena B top a b tmp wb mid row rb root i count : ℕ) (t : Table)
    (L : List ParseSymbol) (e : Edit) (old : Table) (T : List ℕ)
    (goodEdit goodQuery : ℕ → Program) (η : ℕ → BitVec w) (c : Config w),
    let P := NativeInstallUpdateHandlers.program prob arena goodEdit goodQuery
    let next := FixedScaleDispatch.startPc prob arena
    c.pc = FixedScaleDispatch.endPc next →
    NativeRejectedEditHandler.Input σ w B top a b tmp wb mid row rb root i count t L e old T c →
    ∃ (cost endAt id : ℕ) (L' : List ParseSymbol),
      cost ≤ budget t old e i id ∧
      endAt ≤ top + allocated t e + NativeRawBaseReplacement.used e +
        spliceWords old (replacement e id) i e.oldLength ∧
      endAt ≤ wb ∧ top ≤ endAt ∧ L <+: L' ∧ L'.length ≤ L.length + e.newLength ∧
      let d := run P η c cost
      d.pc = next ∧ IsCompleted P d ∧
      (∀ j < cost, ¬IsCompleted P (run P η c j)) ∧ d.input = [] ∧ d.output = c.output ∧
      (d.mem commitCell).toNat = count + 1 ∧ (d.mem flagCell).toNat = 1 ∧
      ResultImage (cap σ) B endAt wb rb i id t L' e old T (observe d) ∧
      wordsAt (observe d).mem base [a,b,tmp,(d.mem directory).toNat,rb,wb,mid,row] ∧
      (∀ j, 128 ≤ j → j ≠ commitCell →
        ¬NativeRunRejectedEdit.writes wb rb mid row top endAt id j → d.mem j = c.mem j) ∧
      ∀ j ≤ cost, (run P η c j).coinPos = c.coinPos ∧
        usedCells (run P η c j) ≤ usedCells c + (budget t old e i id : ℕ)

end DynApproxIdx.Main.NativeRejectedEditHandlerFloor


