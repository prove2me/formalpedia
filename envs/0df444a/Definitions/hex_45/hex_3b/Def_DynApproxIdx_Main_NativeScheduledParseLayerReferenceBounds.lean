-- Prove2me | Definitions.hex_45.hex_3b.Def_DynApproxIdx_Main_NativeScheduledParseLayerReferenceBounds
-- name    : DynApproxIdx_Main_NativeScheduledParseLayerReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T14:17:05.697512+00:00
-- url     : https://prove2.me/theorems/453b89c5-9095-5795-98bb-25247265f844
-- title:
--   One scheduled edit preserves all parse-level global ID bounds
-- statement:
--   If level zero starts from in-range ingress rows and each next level consumes the previous plan's emitted rows, then each successful scheduled parse-layer splice preserves the invariant that all stored parse-level identifiers fit the current shared vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_28.hex_94.Def_DynApproxIdx_Main_NativeScheduledPlanCurrentRowsReferenceBounds
import Definitions.hex_82.hex_f1.Def_DynApproxIdx_Main_NativeGoodParseLayerReferenceBoundsFromRows

namespace DynApproxIdx.Main.NativeScheduledParseLayerReferenceBounds
open NativeScheduledPlanCurrentRowsReferenceBounds NativeGoodParseLayerReferenceBoundsFromRows
open NativeExecuteEditLayer NativeFinishEditPatch NativeConcretePlanPatchRows
open NativeReplacementTree OrderedNameTable MeasuredSequence NumericParsePass

/-- The actual ingress-plus-previous-publication row schedule supplies the row bounds needed to
advance the persistent per-level reference invariant after each emitted edit layer. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (H : ℕ) (xs : ℕ → OrderedNameTable.Table)
    (p : ℕ → Plan) (Lnew : ℕ → List ParseSymbol)
    (so sn wo wn root : ℕ → ℕ) (s d : ℕ → DynBrooks.Config bits)
    (base : List NativeReplacementTree.Row) (Lbase : List ParseSymbol),
    (p 0).vocabulary = Lbase →
    (∀ k, k + 1 < H → (p (k + 1)).vocabulary = Lnew k ∧
      Emitted (p k) ((p k).relay (so k) (sn k) Lbase (Lnew k))
        (wo k) (wn k) (root k) (s k) (d k)) →
    (∀ k, k < H → (p k).current.rows =
      if k = 0 then base else NativeConcretePlanPatchRows.newRows (p (k - 1))) →
    (∀ r ∈ base, r.2 < Lbase.length) →
    ∀ j, j + 1 < H →
      NativeParseLevelsReferenceBounds.Holds H xs (p j).vocabulary →
      (p j).current.pass = j →
      (p j).current.original = xs j →
      Sound orderOps (p j).current.original →
      (p j).current.result = splice orderOps (p j).current.original (p j).current.cut
        (p j).current.remove
        (build (p j).current.widths (p j).current.sides (p j).current.rows) →
      NativeParseLevelsReferenceBounds.Holds H
        (Function.update xs j (p j).current.result) (Lnew j)

end DynApproxIdx.Main.NativeScheduledParseLayerReferenceBounds


