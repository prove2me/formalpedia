-- Prove2me | Definitions.hex_ba.hex_52.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsCommonVocabulary
-- name    : DynApproxIdx_Main_NativeScheduledConcreteRowsCommonVocabulary
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:01:58.075808+00:00
-- url     : https://prove2.me/theorems/ba52714b-4224-5ec0-a490-7f882fe955a8
-- title:
--   Concrete paired rows realize the successor schedule patch in one vocabulary
-- statement:
--   For an aligned parse-level edit, paired publication extends the intermediate vocabulary with the new-side names. Both physical row lists therefore decode in the final vocabulary and realize the scheduled patch at the next hierarchy level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule and paired replacement publication invariants.

import Definitions.hex_c2.hex_46.Def_DynApproxIdx_Main_NativeConcretePublishedCommonVocabulary
import Definitions.hex_38.hex_10.Def_DynApproxIdx_Main_NativeParsePatchSchedule

namespace DynApproxIdx.Main.NativeScheduledConcreteRowsCommonVocabulary
open NativeConcretePublishedCommonVocabulary NativeExecuteEditLayer NativeParsePatchSchedule
open NativeEditLayerMeaning NativeReplacementTree NativeFaithfulExtend

/-- Every emitted level transition realizes its scheduled successor patch with both concrete row
arrays decoded under the final vocabulary shared by the paired publication. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (ops : ℕ → FragmentPass)
    (trees : ℕ → MeasuredSequence.Seq ParseSymbol MeasuredParseEndpoints.Info)
    (initial : LocalParseSplice.Patch) (j : ℕ) (p : Plan)
    (so sn wo wn root : ℕ) (Lmid Lnew : List ParseSymbol) (s d : DynBrooks.Config bits),
    p.op = ops j →
    NativeEditLayerMeaning.asMeasured p p.current.original = trees j →
    NativeEditLayerMeaning.Aligned p (NativeParsePatchSchedule.patchAt ops trees initial j) →
    Emitted p (p.relay so sn Lmid Lnew) wo wn root s d →
    (NativeConcretePlanPatchRows.oldRows p).map (fun r => vocDec Lnew r.2) =
      (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).old ∧
    (NativeConcretePlanPatchRows.newRows p).map (fun r => vocDec Lnew r.2) =
      (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).new

end DynApproxIdx.Main.NativeScheduledConcreteRowsCommonVocabulary


