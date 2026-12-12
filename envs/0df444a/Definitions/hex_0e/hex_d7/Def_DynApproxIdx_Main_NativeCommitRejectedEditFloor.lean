-- Prove2me | Definitions.hex_0e.hex_d7.Def_DynApproxIdx_Main_NativeCommitRejectedEditFloor
-- name    : DynApproxIdx_Main_NativeCommitRejectedEditFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:21:28.868071+00:00
-- url     : https://prove2.me/theorems/0ed7a70d-0e20-5197-ba82-304053eaf296
-- title:
--   Linked rejected edits preserve the fallback cursor floor
-- statement:
--   When the rejected raw-edit routine is linked into the full word-RAM dispatcher, its resulting cursor remains at least the previous cursor, while the handler still completes the edit with the established output, correctness, time, and space guarantees.
-- source:
--   The linked rejected-edit handler and the checked monotonicity theorem for its raw base-edit component.

import Definitions.hex_9c.hex_1a.Def_DynApproxIdx_Main_NativeCommitRejectedEdit

namespace DynApproxIdx.Main.NativeCommitRejectedEditFloor
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table)
open NativeLetterIngress (Edit allocated)
open SignatureArena (spliceWords encode)
open NativeRawBaseEditMeaning (replacement)
open NativeRawBaseEdit (ResultImage)
open NativeFallbackEditFrame (base)
open NativeNumericFormation (wordsAt)
open FixedScaleController (header directory observe)
open NativeRejectedHardQuery (flagCell commitCell)

open NativeCommitRejectedEdit (Width Code work bodyEnd)

/-- The linked rejected-edit handler additionally retains the fallback heap cursor floor. -/
def Spec : Prop :=
  ∀ (σ w B top a b tmp wb mid row rb root i count : ℕ) (t : Table)
    (L : List ParseSymbol) (e : Edit) (old : Table) (T : List ℕ)
    (s : NatState),
    NativeRunRejectedEdit.Input (cap σ) B top a b tmp wb mid row rb root i t L e old T s →
    s.input = [] → s.mem commitCell = count → count + 1 < cap σ → Width σ w →
    ∀ (P : Program) (η : ℕ → BitVec w) (pc ret next : ℕ) (c : Config w),
      c.pc = pc → Code P pc ret next → Matches s (view c) →
      ∃ (cost endAt id : ℕ) (L' : List ParseSymbol),
        cost ≤ work t old e i id ∧
        endAt ≤ top + allocated t e + NativeRawBaseReplacement.used e +
          spliceWords old (replacement e id) i e.oldLength ∧
        endAt ≤ wb ∧ top ≤ endAt ∧ L <+: L' ∧ L'.length ≤ L.length + e.newLength ∧
        let d := run P η c cost
        d.pc = next ∧ complete P η c = some d ∧ time P η c = (cost : ℕ∞) ∧
        d.input = [] ∧ d.output = c.output ∧ (d.mem commitCell).toNat = count + 1 ∧
        (d.mem flagCell).toNat = 1 ∧
        ResultImage (cap σ) B endAt wb rb i id t L' e old T (observe d) ∧
        wordsAt (observe d).mem base [a,b,tmp,(d.mem directory).toNat,rb,wb,mid,row] ∧
        (∀ j, 128 ≤ j → j ≠ commitCell →
          ¬NativeRunRejectedEdit.writes wb rb mid row top endAt id j → d.mem j = c.mem j) ∧
        ∀ j ≤ cost, (run P η c j).coinPos = c.coinPos ∧
          usedCells (run P η c j) ≤ usedCells c + (work t old e i id : ℕ)

end DynApproxIdx.Main.NativeCommitRejectedEditFloor


