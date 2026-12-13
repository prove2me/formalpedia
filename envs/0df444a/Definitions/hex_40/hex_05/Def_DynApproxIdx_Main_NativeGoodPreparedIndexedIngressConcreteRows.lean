-- Prove2me | Definitions.hex_40.hex_05.Def_DynApproxIdx_Main_NativeGoodPreparedIndexedIngressConcreteRows
-- name    : DynApproxIdx_Main_NativeGoodPreparedIndexedIngressConcreteRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T04:14:59.174466+00:00
-- url     : https://prove2.me/theorems/4005cbe6-12b2-5727-ac88-06f354490301
-- title:
--   Use the modeled canonical vocabulary to construct ingress and hierarchy replacement rows
-- statement:
--   Given a maintained parse image whose level-zero vocabulary is modeled and canonically named, rebase its decoder to the edit's ingress vocabulary. This preserves the image and all represented level texts, makes the ingress identifier decode to the edited letter, and lets the ingress base row plus each emitted transition construct physical old and new rows at every scheduled parse level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing letter ingress, canonical vocabulary, and scheduled parse replacement invariants.

import Definitions.hex_29.hex_44.Def_DynApproxIdx_Main_NativeGoodPreparedIndexedDecoderRebase
import Definitions.hex_01.hex_69.Def_DynApproxIdx_Main_NativeScheduledConcreteRowArrays
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeGoodPreparedIndexedIngressConcreteRows
open NativeGoodPreparedIndexedDecoderRebase NativeGoodPreparedDecoderRebase
open NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodTextPatchSchedule
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeExecuteEditLayer NativeReplacementTree NativeEditLayerMeaning
open NativeFaithfulExtend NativeNumericFormation NativeMeasuredSplice
open NativeScheduledConcreteRowArrays FixedScaleController

/-- A modeled, canonically named level-zero vocabulary lets the edit ingress rebase the decoder
to its newly named symbol, after which the ingress row and emitted transitions construct the
physical replacement arrays for the full scheduled parse hierarchy. -/
def Spec : Prop :=
  ∀ (w sc M X E N C D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
    NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
      (e : NativeLetterIngress.Edit) (s u d : RangeTree.RAM.NatState)
      (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e ts s u d words L' →
    0 < H →
    (∀ parseTop (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
        (NativeGoodPairedImage.state m) →
      (∀ j, j < H → NativeEditFringes.sequence (decs j)
        (DualPatchFringes.form (xs j)) = NativeGoodTextImage.levelText ops
          (ts.map ParseSymbol.letter) j) →
      NumericParsePass.models (xs 0) L ∧ L.Nodup ∧
      names 0 = NativeFaithfulExtend.vocName L) →
    ∃ (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ),
      NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
        (NativeGoodPairedImage.state m) ∧
    ∀ (p : ℕ → NativeExecuteEditLayer.Plan) (Lmid Lnew : ℕ → List ParseSymbol)
      (so sn wo wn root : ℕ → ℕ) (c z : ℕ → DynBrooks.Config w),
      (∀ j, j+1 < H → decs (j+1) = NativeFaithfulExtend.vocDec (Lnew j)) →
      (∀ j, j+1 < H →
        (p j).op = ops j ∧
        NativeEditLayerMeaning.asMeasured (p j) (p j).current.original =
          (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names) j ∧
        NativeEditLayerMeaning.Aligned (p j)
          (NativeParsePatchSchedule.patchAt ops
            (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
            (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j) ∧
        NativeExecuteEditLayer.Emitted (p j)
          ((p j).relay (so j) (sn j) (Lmid j) (Lnew j))
          (wo j) (wn j) (root j) (c j) (z j)) →
      ∃ oldRows newRows : ℕ → List NativeReplacementTree.Row,
        ∀ j, j < H →
          (oldRows j).map (fun r => decs j r.2) =
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).old ∧
          (newRows j).map (fun r => decs j r.2) =
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs names)
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).new

end DynApproxIdx.Main.NativeGoodPreparedIndexedIngressConcreteRows


