-- Prove2me | Definitions.hex_0c.hex_e4.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsSize
-- name    : DynApproxIdx_Main_NativeScheduledConcreteRowsSize
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:05:51.622598+00:00
-- url     : https://prove2.me/theorems/0ce44550-a928-5f65-8801-68bb0a17257e
-- title:
--   Linear schedule bounds for concrete replacement-row counts
-- statement:
--   If a paired parse-level plan is aligned with the scheduled splice and emits the corresponding published rows, then each physical old-side and new-side replacement row list has length at most its raw edit length plus twice the next level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule and paired replacement publication invariants.

import Definitions.hex_ba.hex_52.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsCommonVocabulary

namespace DynApproxIdx.Main.NativeScheduledConcreteRowsSize
open NativeScheduledConcreteRowsCommonVocabulary NativeConcretePlanPatchRows
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree NativeFaithfulExtend

/-- Transfer the linear scheduled edit-window bounds to the lengths of the concrete physical
old and new replacement-row arrays emitted at each level. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (ops : ℕ → FragmentPass)
    (trees : ℕ → MeasuredSequence.Seq ParseSymbol MeasuredParseEndpoints.Info)
    (initial : LocalParseSplice.Patch) (j H rawOld rawNew : ℕ) (p : Plan)
    (so sn wo wn root : ℕ) (Lmid Lnew : List ParseSymbol) (s d : DynBrooks.Config bits),
    j < H →
    p.op = ops j →
    NativeEditLayerMeaning.asMeasured p p.current.original = trees j →
    NativeEditLayerMeaning.Aligned p (NativeParsePatchSchedule.patchAt ops trees initial j) →
    Emitted p (p.relay so sn Lmid Lnew) wo wn root s d →
    (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).old.length ≤ rawOld + 2*(j+1) →
    (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).new.length ≤ rawNew + 2*(j+1) →
    (NativeConcretePlanPatchRows.oldRows p).length ≤ rawOld + 2*(j+1) ∧
    (NativeConcretePlanPatchRows.newRows p).length ≤ rawNew + 2*(j+1)

end DynApproxIdx.Main.NativeScheduledConcreteRowsSize


