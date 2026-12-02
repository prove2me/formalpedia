-- Prove2me | solution 1 for SquareMaximality.Dual.CanonicalForestEvents.block_pairwiseDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:36:04.64534+00:00
-- url     : https://prove2.me/submissions/17803f9a-8f87-448e-9342-6d764fb38fc0

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Theorems.hex_60.hex_8b.Thm_SquareMaximality_Dual_canonicalDualEdgeBlock_pairwiseDisjoint


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalForestEvents
variable {A : Finset Point} {R S : ℕ}
namespace SquareMaximality.Dual.CanonicalForestEvents
theorem _root_.solution (d : CanonicalForestEvents A R S) :
    Pairwise fun i j => Disjoint (d.block i) (d.block j) := by
  intro i j hij
  exact (canonicalDualEdgeBlock_pairwiseDisjoint R S A hij).mono
    (d.block_subset i) (d.block_subset j)
end SquareMaximality.Dual.CanonicalForestEvents
