-- Prove2me | Definitions.hex_01.hex_69.Def_DynApproxIdx_Main_NativeScheduledConcreteRowArrays
-- name    : DynApproxIdx_Main_NativeScheduledConcreteRowArrays
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:25:31.217424+00:00
-- url     : https://prove2.me/theorems/01691dd6-ad0d-56bc-8027-bc270db287ab
-- title:
--   Concrete base and transition rows realize every scheduled edit patch
-- statement:
--   Given physical rows for the initial edit and aligned emitted plans for each subsequent level, one obtains concrete old and new row arrays whose handles decode to the scheduled patch at every parse level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule and paired replacement publication invariants.

import Definitions.hex_c2.hex_46.Def_DynApproxIdx_Main_NativeConcretePublishedCommonVocabulary
import Definitions.hex_38.hex_10.Def_DynApproxIdx_Main_NativeParsePatchSchedule
import Definitions.hex_63.hex_e2.Def_DynApproxIdx_Main_NativeEditLayerMeaning

namespace DynApproxIdx.Main.NativeScheduledConcreteRowArrays
open NativeConcretePublishedCommonVocabulary NativeConcretePlanPatchRows
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend

/-- Put the explicit base rows at level zero and each emitted transition's common-vocabulary
rows at the following level, producing physical row arrays for the whole scheduled edit. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (H : ℕ) (ops : ℕ → FragmentPass)
    (trees : ℕ → MeasuredSequence.Seq ParseSymbol MeasuredParseEndpoints.Info)
    (initial : LocalParseSplice.Patch) (decs : ℕ → ℕ → ParseSymbol)
    (p : ℕ → NativeExecuteEditLayer.Plan) (Lmid Lnew : ℕ → List ParseSymbol)
    (so sn wo wn root : ℕ → ℕ) (c z : ℕ → DynBrooks.Config bits)
    (baseOld baseNew : List NativeReplacementTree.Row),
    (∀ j, j+1 < H → decs (j+1) = NativeFaithfulExtend.vocDec (Lnew j)) →
    baseOld.map (fun r => decs 0 r.2) =
      (NativeParsePatchSchedule.patchAt ops trees initial 0).old →
    baseNew.map (fun r => decs 0 r.2) =
      (NativeParsePatchSchedule.patchAt ops trees initial 0).new →
    (∀ j, j+1 < H →
      (p j).op = ops j ∧
      NativeEditLayerMeaning.asMeasured (p j) (p j).current.original = trees j ∧
      NativeEditLayerMeaning.Aligned (p j) (NativeParsePatchSchedule.patchAt ops trees initial j) ∧
      NativeExecuteEditLayer.Emitted (p j)
        ((p j).relay (so j) (sn j) (Lmid j) (Lnew j)) (wo j) (wn j) (root j) (c j) (z j)) →
    ∃ oldRows newRows : ℕ → List NativeReplacementTree.Row,
      ∀ j, j < H →
        (oldRows j).map (fun r => decs j r.2) =
          (NativeParsePatchSchedule.patchAt ops trees initial j).old ∧
        (newRows j).map (fun r => decs j r.2) =
          (NativeParsePatchSchedule.patchAt ops trees initial j).new

end DynApproxIdx.Main.NativeScheduledConcreteRowArrays


