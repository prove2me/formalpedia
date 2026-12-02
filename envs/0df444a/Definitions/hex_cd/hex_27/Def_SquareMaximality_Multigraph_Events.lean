-- Prove2me | Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
-- name    : SquareMaximality_Multigraph_Events
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:19:50.583053+00:00
-- url     : https://prove2.me/theorems/cd2733c2-c156-57dc-add6-eb698e891191
-- title:
--   Events
-- statement:
--   Definitions and structural lemmas for Events, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Events.lean

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Data.Real.Basic
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Multigraph
namespace LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
noncomputable def spanningTrees : Finset G.SpanningTree := by
  classical
  exact Finset.univ
noncomputable def spanningTreesContaining (F : Finset E) : Finset G.SpanningTree := by
  classical
  exact G.spanningTrees.filter fun T => F ⊆ T.1
noncomputable def containmentCount (F : Finset E) : ℕ :=
  (G.spanningTreesContaining F).card
noncomputable def containmentRatio (F : Finset E) : ℝ :=
  (G.containmentCount F : ℝ) / (G.spanningTreeCount : ℝ)
def IsEdgeForest (F : Finset E) : Prop :=
  ∃ T : G.SpanningTree, F ⊆ T.1
noncomputable def unionEdgeBlocks {ι : Type*} [Fintype ι]
    (F : ι → Finset E) : Finset E := by
  classical
  exact Finset.univ.biUnion F
def ForestBlockNegativeCorrelation : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (F : ι → Finset E),
    Pairwise (fun i j => Disjoint (F i) (F j)) →
    G.IsEdgeForest (unionEdgeBlocks F) →
    G.containmentRatio (unionEdgeBlocks F) ≤
      ∏ i, G.containmentRatio (F i)
end LabeledMultigraph
end SquareMaximality.Multigraph


