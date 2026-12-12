-- Prove2me | Definitions.hex_91.hex_2e.Def_DynApproxIdx_Main_NativeGoodPreparedPatchWindows
-- name    : DynApproxIdx_Main_NativeGoodPreparedPatchWindows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T09:31:03.757353+00:00
-- url     : https://prove2.me/theorems/912ebca2-4353-5c20-be41-4d144897ed35
-- title:
--   Per-level windows for a prepared dynamic edit
-- statement:
--   For a maintained parse hierarchy and a prepared insertion or deletion, each compressed level admits a decomposition into an unchanged prefix, the old local patch, a shared suffix, and the new local patch. The old and new window lengths grow by at most two symbols per level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support lemma for DynApproxIdx.Main.theorem_1_1, combining the levelwise edit bound with the exact prefix and suffix decomposition of a local patch.

import Definitions.hex_c5.hex_96.Def_DynApproxIdx_Main_NativeGoodPreparedPatchScheduleBounds
import Definitions.hex_36.hex_da.Def_DynApproxIdx_Main_NativePatchWindowCoordinates

namespace DynApproxIdx.Main.NativeGoodPreparedPatchWindows
open NativeGoodTextImage NativeGoodPairedImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeGoodTextPatchSchedule
open NativeParsePatchSchedule NativePatchWindowCoordinates
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable LocalParseSplice
open FixedScaleController (PassRow)

/-- A prepared good-mode edit and its maintained semantic image expose the concrete token
prefix and suffix surrounding the replacement window at every compressed level. The two
window lengths retain the levelwise linear growth bound needed by physical buffer planning. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
      (L : List ParseSymbol) (e : NativeLetterIngress.Edit)
      (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
      NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
      ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
        (dones : NativeNumericFormation.Pass → Finset ℕ)
        (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
        ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
          (NativeGoodPairedImage.state m) ∧
        (∀ j, j < H → NativeEditFringes.sequence (decs j)
          (DualPatchFringes.form (xs j)) = levelText ops (ts.map ParseSymbol.letter) j) ∧
        ∀ j, j ≤ H →
          ∃ (pre suf : List ParseSymbol),
            pre.length = (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).start ∧
            levelText ops (ts.map ParseSymbol.letter) j =
              pre ++ (NativeParsePatchSchedule.patchAt ops
                (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
                (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).old ++ suf ∧
            levelText ops (((e.operation i).apply ts).map ParseSymbol.letter) j =
              pre ++ (NativeParsePatchSchedule.patchAt ops
                (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
                (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).new ++ suf ∧
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).old.length ≤
                (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).old.length + 2*j ∧
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).new.length ≤
                (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)).new.length + 2*j

end DynApproxIdx.Main.NativeGoodPreparedPatchWindows


