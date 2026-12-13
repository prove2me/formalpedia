-- Prove2me | Definitions.hex_10.hex_64.Def_DynApproxIdx_Main_NativeScheduledConcreteRows
-- name    : DynApproxIdx_Main_NativeScheduledConcreteRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:50:16.057773+00:00
-- url     : https://prove2.me/theorems/1064b023-2ea1-53d4-8f81-36fe3b761e80
-- title:
--   Concrete rows realize the next scheduled patch
-- statement:
--   At any parse hierarchy level, an emitted plan whose measured tree and input edit are the scheduled ones has physical old and new row handles that decode exactly to the old and new sides of the next scheduled patch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule, aligned edit-layer semantics, and paired word-RAM patch executor.

import Definitions.hex_75.hex_c7.Def_DynApproxIdx_Main_NativeConcreteAlignedPlanRows
import Definitions.hex_38.hex_10.Def_DynApproxIdx_Main_NativeParsePatchSchedule

namespace DynApproxIdx.Main.NativeScheduledConcreteRows
open NativeConcreteAlignedPlanRows NativeExecuteEditLayer NativeFinishEditPatch
open NativeEditLayerMeaning NativeParsePatchSchedule NativeReplacementTree NativeFaithfulExtend

/-- At any hierarchy level, an emitted plan whose measured tree and input edit are the scheduled
ones has physical row handles decoding exactly to the next scheduled patch's old/new token lists. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (ops : ℕ → FragmentPass) (trees : ℕ → MeasuredSequence.Seq ParseSymbol MeasuredParseEndpoints.Info)
    (initial : LocalParseSplice.Patch) (j : ℕ) (p : Plan)
    (so sn wo wn root : ℕ) (Lmid Lnew : List ParseSymbol) (s d : DynBrooks.Config bits),
    p.op = ops j →
    NativeEditLayerMeaning.asMeasured p p.current.original = trees j →
    NativeEditLayerMeaning.Aligned p (NativeParsePatchSchedule.patchAt ops trees initial j) →
    Emitted p (p.relay so sn Lmid Lnew) wo wn root s d →
    (NativeConcretePlanPatchRows.oldRows p).map (fun r => vocDec Lmid r.2) =
      (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).old ∧
    (NativeConcretePlanPatchRows.newRows p).map (fun r => vocDec Lnew r.2) =
      (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).new

end DynApproxIdx.Main.NativeScheduledConcreteRows


