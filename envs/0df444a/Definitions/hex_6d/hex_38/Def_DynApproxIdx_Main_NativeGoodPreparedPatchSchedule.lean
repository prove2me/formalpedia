-- Prove2me | Definitions.hex_6d.hex_38.Def_DynApproxIdx_Main_NativeGoodPreparedPatchSchedule
-- name    : DynApproxIdx_Main_NativeGoodPreparedPatchSchedule
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T08:52:40.629343+00:00
-- url     : https://prove2.me/theorems/6d38a507-0bc6-553e-b7b8-bf71dfa49d0f
-- title:
--   Connect prepared edits to the all-level parse patch schedule
-- statement:
--   A prepared good-mode edit provides a local patch from the current raw text to its edited form. When the current text is represented by the maintained parse image, this patch propagates through all stored compression levels using their old measured trees.
-- source:
--   Dynamic Approximate Text Indexing, edit ingress and multi-level parse repair.

import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory
import Definitions.hex_b4.hex_f6.Def_DynApproxIdx_Main_NativeGoodTextPatchSchedule

namespace DynApproxIdx.Main.NativeGoodPreparedPatchSchedule
open NativeGoodTextImage NativeGoodPairedImage NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeGoodTextPatchSchedule
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable LocalParseSplice
open FixedScaleController (PassRow)

/-- The good-mode ingress produces the level-zero patch. The semantic parse image
then propagates that same edit through every stored compression level. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
      (L : List ParseSymbol) (e : NativeLetterIngress.Edit)
      (s u d : RangeTree.RAM.NatState) (words : ℕ) (L' : List ParseSymbol),
      (prepared : NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L') →
      ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
        (dones : NativeNumericFormation.Pass → Finset ℕ)
        (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
        ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
          (NativeGoodPairedImage.state m) ∧
        (∀ j, j < H → NativeEditFringes.sequence (decs j)
          (DualPatchFringes.form (xs j)) = levelText ops (ts.map ParseSymbol.letter) j) ∧
        ∀ j, j ≤ H →
          LocalParseSplice.applies
            (NativeParsePatchSchedule.patchAt ops
              (measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j)
            (levelText ops (ts.map ParseSymbol.letter) j)
            (levelText ops (((e.operation i).apply ts).map ParseSymbol.letter) j)

end DynApproxIdx.Main.NativeGoodPreparedPatchSchedule


