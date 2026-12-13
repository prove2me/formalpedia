-- Prove2me | Definitions.hex_3b.hex_35.Def_DynApproxIdx_Main_NativeGoodPreparedEmptyIngressConcreteRows
-- name    : DynApproxIdx_Main_NativeGoodPreparedEmptyIngressConcreteRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T05:00:59.437409+00:00
-- url     : https://prove2.me/theorems/3b35f5a1-d4e5-5c3f-9568-b97e0ab23838
-- title:
--   Concrete scheduled rows from an empty parse level
-- statement:
--   For a level-zero parse table with no old contexts, a prepared single-symbol ingress determines the newly inserted symbol directly. The decoder can be rebased to that symbol, and the initial row together with aligned emitted parse transitions yields concrete old and new row lists whose decoded contents equal the scheduled parse patches at every level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission, Sections 3 and 9 on parse updates.

import Definitions.hex_1a.hex_e5.Def_DynApproxIdx_Main_NativeGoodPreparedEmptyDecoderRebase
import Definitions.hex_01.hex_69.Def_DynApproxIdx_Main_NativeScheduledConcreteRowArrays

namespace DynApproxIdx.Main.NativeGoodPreparedEmptyIngressConcreteRows
open NativeGoodTextImage NativeParseLevelsNoLetter NativeGoodTextPatchSchedule
open NativeLetterIngress NativeStartEditDirectory NativeParsePatchSchedule
open NativeExecuteEditLayer NativeReplacementTree NativeEditLayerMeaning
open NativeNumericFormation NativeMeasuredSplice NativeScheduledConcreteRowArrays
open FixedScaleController OrderedNameTable NativeEditFringes DualPatchFringes

/-- For an edit whose old level-zero dictionary is empty, decoder rebasing supplies the ingress
symbol directly and the row arrays for the complete scheduled hierarchy need no separate
vocabulary-model or canonical-name premise. -/
def Spec : Prop :=
  ∀ (w D H U : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) (ts : List ℕ)
    (m : ℕ → BitVec w) (parseTop : ℕ) (rows : ℕ → PassRow)
    (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
    NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
      (NativeGoodPairedImage.state m) →
    xs 0 = none →
    (∀ j, j < H → NativeEditFringes.sequence (decs j)
      (DualPatchFringes.form (xs j)) = NativeGoodTextImage.levelText ops
        (ts.map ParseSymbol.letter) j) →
    ∀ (R B top wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
      (e : NativeLetterIngress.Edit) (s u d : RangeTree.RAM.NatState)
      (words : ℕ) (L' : List ParseSymbol),
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t [] e ts s u d words L' →
    0 < H →
    ∃ (decs' : ℕ → ℕ → ParseSymbol) (names' : ℕ → ParseSymbol → ℕ),
      NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs' names'
        (NativeGoodPairedImage.state m) ∧
      (∀ j, j < H → NativeEditFringes.sequence (decs' j)
        (DualPatchFringes.form (xs j)) = NativeGoodTextImage.levelText ops
          (ts.map ParseSymbol.letter) j) ∧
      ∀ (p : ℕ → NativeExecuteEditLayer.Plan) (Lmid Lnew : ℕ → List ParseSymbol)
        (so sn wo wn root : ℕ → ℕ) (c z : ℕ → DynBrooks.Config w),
        (∀ j, j+1 < H → decs' (j+1) = NativeFaithfulExtend.vocDec (Lnew j)) →
        (∀ j, j+1 < H →
          (p j).op = ops j ∧
          NativeEditLayerMeaning.asMeasured (p j) (p j).current.original =
            (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs' names') j ∧
          NativeEditLayerMeaning.Aligned (p j)
            (NativeParsePatchSchedule.patchAt ops
              (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs' names')
              (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j) ∧
          NativeExecuteEditLayer.Emitted (p j)
            ((p j).relay (so j) (sn j) (Lmid j) (Lnew j))
            (wo j) (wn j) (root j) (c j) (z j)) →
        ∃ oldRows newRows : ℕ → List NativeReplacementTree.Row,
          ∀ j, j < H →
            (oldRows j).map (fun r => decs' j r.2) =
              (NativeParsePatchSchedule.patchAt ops
                (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs' names')
                (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).old ∧
            (newRows j).map (fun r => decs' j r.2) =
              (NativeParsePatchSchedule.patchAt ops
                (NativeGoodTextPatchSchedule.measuredAt ops D H parseTop U rows xs decs' names')
                (NativeLetterIngress.Cut e i (NativeLetterIngress.editLetter e ts i)) j).new

end DynApproxIdx.Main.NativeGoodPreparedEmptyIngressConcreteRows


