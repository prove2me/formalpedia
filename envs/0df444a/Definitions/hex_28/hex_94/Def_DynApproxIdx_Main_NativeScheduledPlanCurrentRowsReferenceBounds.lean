-- Prove2me | Definitions.hex_28.hex_94.Def_DynApproxIdx_Main_NativeScheduledPlanCurrentRowsReferenceBounds
-- name    : DynApproxIdx_Main_NativeScheduledPlanCurrentRowsReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:12:21.069788+00:00
-- url     : https://prove2.me/theorems/2894d092-77ca-50a6-aa33-fa503a1c37fc
-- title:
--   Scheduled plan rows inherit bounds from the previous publication
-- statement:
--   When level zero uses bounded ingress rows and each later level uses the concrete new rows emitted by its predecessor, every plan's replacement-row identifiers are valid in that plan's vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_bc.hex_a8.Def_DynApproxIdx_Main_NativeConcretePlanPatchRows
import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeScheduledPlanCurrentRowsReferenceBounds
open NativeConcretePlanPatchRows NativeExecuteEditLayer NativeFinishEditPatch
open NativeReplacementTree NumericParsePass

/-- The replacement rows at a level are either the explicitly seeded base rows or the concrete
new rows emitted by the preceding level. Their IDs therefore fit the vocabulary used by the
current plan. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (H : ℕ) (p : ℕ → Plan) (Lnew : ℕ → List ParseSymbol)
    (so sn wo wn root : ℕ → ℕ) (s d : ℕ → DynBrooks.Config bits)
    (base : List NativeReplacementTree.Row) (Lbase : List ParseSymbol),
    (p 0).vocabulary = Lbase →
    (∀ j, j + 1 < H → (p (j + 1)).vocabulary = Lnew j ∧
      Emitted (p j) ((p j).relay (so j) (sn j) (Lbase) (Lnew j))
        (wo j) (wn j) (root j) (s j) (d j)) →
    (∀ j, j < H → (p j).current.rows =
      if j = 0 then base else NativeConcretePlanPatchRows.newRows (p (j - 1))) →
    (∀ r ∈ base, r.2 < Lbase.length) →
    ∀ j, j < H → ∀ r ∈ (p j).current.rows, r.2 < (p j).vocabulary.length

end DynApproxIdx.Main.NativeScheduledPlanCurrentRowsReferenceBounds


