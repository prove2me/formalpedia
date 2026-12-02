-- Prove2me | solution 1 for SquareMaximality.Dual.CanonicalForestEvents.block_subset_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:30:20.998054+00:00
-- url     : https://prove2.me/submissions/008219cc-dad5-4657-9bf3-5e36765a1853

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Theorems.hex_0d.hex_38.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mem_unionEdgeBlocks
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mem_unionEdgeBlocks



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalForestEvents
variable {A : Finset Point} {R S : ℕ}
namespace SquareMaximality.Dual.CanonicalForestEvents
theorem _root_.solution (d : CanonicalForestEvents A R S) (i) :
    d.block i ⊆ Multigraph.LabeledMultigraph.unionEdgeBlocks d.block := by
  intro e he
  exact Multigraph.LabeledMultigraph.mem_unionEdgeBlocks.mpr ⟨i, he⟩
end SquareMaximality.Dual.CanonicalForestEvents
