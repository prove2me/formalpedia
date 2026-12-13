-- Prove2me | Definitions.hex_64.hex_1e.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsTotal
-- name    : DynApproxIdx_Main_NativeScheduledConcreteRowsTotal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T03:08:10.873037+00:00
-- url     : https://prove2.me/theorems/641ec894-298c-58fa-84f8-2ab5137ee06e
-- title:
--   Total physical row budget across emitted parse-level patches
-- statement:
--   Across a hierarchy of height $H$, an aligned, emitted paired patch at each level produces old and new physical replacement row lists whose total number of rows is at most $H$ times the raw edit size plus the linear growth allowance for all levels.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing parse-patch schedule and paired replacement publication invariants.

import Definitions.hex_0c.hex_e4.Def_DynApproxIdx_Main_NativeScheduledConcreteRowsSize

namespace DynApproxIdx.Main.NativeScheduledConcreteRowsTotal
open NativeScheduledConcreteRowsSize NativeConcretePlanPatchRows
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend

/-- Sum the concrete old/new row arrays emitted over a complete hierarchy. The linear scheduled
window bounds imply a total physical replacement-row budget proportional to hierarchy height. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (H rawOld rawNew : ℕ) (ops : ℕ → FragmentPass)
    (trees : ℕ → MeasuredSequence.Seq ParseSymbol MeasuredParseEndpoints.Info)
    (initial : LocalParseSplice.Patch)
    (p : ℕ → Plan) (so sn wo wn root : ℕ → ℕ)
    (Lmid Lnew : ℕ → List ParseSymbol) (s d : ℕ → DynBrooks.Config bits),
    (∀ j, j < H → (p j).op = ops j) →
    (∀ j, j < H → NativeEditLayerMeaning.asMeasured (p j) (p j).current.original = trees j) →
    (∀ j, j < H → NativeEditLayerMeaning.Aligned (p j) (NativeParsePatchSchedule.patchAt ops trees initial j)) →
    (∀ j, j < H → Emitted (p j) ((p j).relay (so j) (sn j) (Lmid j) (Lnew j))
      (wo j) (wn j) (root j) (s j) (d j)) →
    (∀ j, j < H → (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).old.length ≤ rawOld + 2*(j+1)) →
    (∀ j, j < H → (NativeParsePatchSchedule.patchAt ops trees initial (j+1)).new.length ≤ rawNew + 2*(j+1)) →
    (∑ j ∈ Finset.range H,
      ((NativeConcretePlanPatchRows.oldRows (p j)).length +
        (NativeConcretePlanPatchRows.newRows (p j)).length)) ≤
      H * (rawOld + rawNew + 4*H)

end DynApproxIdx.Main.NativeScheduledConcreteRowsTotal


