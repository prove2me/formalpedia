-- Prove2me | Definitions.hex_92.hex_5e.Def_DynApproxIdx_Main_NativeConcretePublishedPlanRows
-- name    : DynApproxIdx_Main_NativeConcretePublishedPlanRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:39:50.065362+00:00
-- url     : https://prove2.me/theorems/925eb9e8-009f-5ebd-a456-d8399e747d37
-- title:
--   Decode paired publication rows as patch tokens
-- statement:
--   When the paired edit executor emits a plan, its spelling results identify the actual old and new physical row handles with the old and new token sequences of the localized parse patch. The new-side handles are interpreted after the old-side dictionary update.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing paired patch executor and localized parse-edit representation.

import Definitions.hex_1a.hex_23.Def_DynApproxIdx_Main_NativeConcretePlanRowsRealizePatch
import Definitions.hex_66.hex_31.Def_DynApproxIdx_Main_NativeFinishEditPatch

namespace DynApproxIdx.Main.NativeConcretePublishedPlanRows
open NativeConcretePlanRowsRealizePatch NativeConcretePlanPatchRows NativeExecuteEditLayer NativeFinishEditPatch
open NativeReplacementTree NativeFaithfulExtend NumericParsePass

/-- The `Emitted` result of the paired executor supplies exactly the old/new spelling facts
needed to decode both concrete physical row lists as the plan's localized patch. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p : Plan) (so sn wo wn root : ℕ)
    (Lmid Lnew : List ParseSymbol) (s d : DynBrooks.Config bits),
    p.patch.old = p.left.target p.edges → p.patch.new = p.right.target p.edges →
    Emitted p (p.relay so sn Lmid Lnew) wo wn root s d →
    (oldRows p).map (fun r => vocDec Lmid r.2) = p.patch.old ∧
    (newRows p).map (fun r => vocDec Lnew r.2) = p.patch.new

end DynApproxIdx.Main.NativeConcretePublishedPlanRows


