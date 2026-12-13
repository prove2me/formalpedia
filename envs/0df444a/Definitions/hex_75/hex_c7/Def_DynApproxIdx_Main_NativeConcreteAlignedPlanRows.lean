-- Prove2me | Definitions.hex_75.hex_c7.Def_DynApproxIdx_Main_NativeConcreteAlignedPlanRows
-- name    : DynApproxIdx_Main_NativeConcreteAlignedPlanRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:43:59.938487+00:00
-- url     : https://prove2.me/theorems/75c748c0-d776-5eaa-b495-5882e38440a0
-- title:
--   Aligned plan rows realize one semantic recompression step
-- statement:
--   If an executable patch plan is aligned with an abstract localized edit, then the old and new physical row arrays produced by its paired publication decode exactly to the old and new token sequences of the resulting recompression step.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing local parse-edit recurrence and paired word-RAM patch executor.

import Definitions.hex_92.hex_5e.Def_DynApproxIdx_Main_NativeConcretePublishedPlanRows
import Definitions.hex_63.hex_e2.Def_DynApproxIdx_Main_NativeEditLayerMeaning

namespace DynApproxIdx.Main.NativeConcreteAlignedPlanRows
open NativeConcretePublishedPlanRows NativeExecuteEditLayer NativeFinishEditPatch
open NativeEditLayerMeaning LocalParseSplice

/-- When a runtime plan is aligned with an abstract localized edit, the physical rows emitted by
the paired executor decode to the old and new sides of exactly one semantic recompression step. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p : Plan) (edit : LocalParseSplice.Patch)
    (so sn wo wn root : ℕ) (Lmid Lnew : List ParseSymbol) (s d : DynBrooks.Config bits),
    Aligned p edit →
    Emitted p (p.relay so sn Lmid Lnew) wo wn root s d →
    let tree := asMeasured p p.current.original
    let step := LocalParseSplice.levelStep p.op tree edit
    (NativeConcretePlanPatchRows.oldRows p).map (fun r => NativeFaithfulExtend.vocDec Lmid r.2) = step.2.old ∧
    (NativeConcretePlanPatchRows.newRows p).map (fun r => NativeFaithfulExtend.vocDec Lnew r.2) = step.2.new

end DynApproxIdx.Main.NativeConcreteAlignedPlanRows


