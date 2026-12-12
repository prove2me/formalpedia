-- Prove2me | Definitions.hex_b4.hex_b6.Def_DynApproxIdx_Main_NativeGoodTextRawPatch
-- name    : DynApproxIdx_Main_NativeGoodTextRawPatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T08:24:18.66189+00:00
-- url     : https://prove2.me/theorems/b4b65a52-85a0-5e0a-b75e-a0a9cf2cdc6e
-- title:
--   Connect the semantic parse image to the prepared text edit
-- statement:
--   If the persistent parse image decodes its level-zero tree to the current text, then the prepared raw edit supplies the corresponding local text splice from the old text to the edited text. This connects the maintained parse representation to the actual ingress buffers used by an edit.
-- source:
--   Dynamic Approximate Text Indexing, parse representation and local edit updates.

import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodTextRawPatch
open NativeGoodTextImage NativeParseLevelsNoLetter NativeEditFringes DualPatchFringes
open NativeLetterIngress NativeStartEditDirectory OrderedNameTable FixedScaleController NativeParseLevels NativeNumericFormation NativeMeasuredSplice

/-- Expose the exact level-zero text and the prepared ingress patch together: the persistent
parse image spells the old text, and the prepared edit's local patch changes it to the new text. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : DynApproxIdx.Main.NativeNumericFormation.Pass → NativeMeasuredSplice.Arena) (es : List Op) (ts : List ℕ)
    (coins : ℕ) (m : ℕ → BitVec w),
    Image w sc M X E N C D H U ops arenas es ts coins m →
    0 < H →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
      (L : List ParseSymbol) (e : DynApproxIdx.Main.NativeLetterIngress.Edit) (s u d : RangeTree.RAM.NatState)
      (words : ℕ) (L' : List ParseSymbol),
      DynApproxIdx.Main.NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
      ∃ (parseTop : ℕ) (rows : ℕ → DynApproxIdx.Main.FixedScaleController.PassRow) (xs : ℕ → OrderedNameTable.Table)
        (dones : DynApproxIdx.Main.NativeNumericFormation.Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
        (names : ℕ → ParseSymbol → ℕ),
        ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
          (NativeGoodPairedImage.state m) ∧
        NativeEditFringes.sequence (decs 0) (DualPatchFringes.form (xs 0)) =
          ts.map ParseSymbol.letter ∧
        LocalParseSplice.applies (DynApproxIdx.Main.NativeLetterIngress.Cut e i (editLetter e ts i))
          (ts.map ParseSymbol.letter)
          (((e.operation i).apply ts).map ParseSymbol.letter)

end DynApproxIdx.Main.NativeGoodTextRawPatch


