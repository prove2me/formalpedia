-- Prove2me | solution 1 for SquareMaximality.Dual.interiorEventBlock_subset_vacancyDualEdges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:36:35.801346+00:00
-- url     : https://prove2.me/submissions/760e65cc-809e-46c1-871c-c770bb84cbc1

import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (j : Fin (interiorFaceStarTreeCount R S A i)) :
    interiorEventBlock R S A i j ⊆
      vacancyDualEdges (canonicalInteriorPrimal R S A i) := by
  intro e he
  obtain ⟨p, rfl⟩ :=
    (mem_ambientBlockOfFaceStarTree
      (interiorFaceStarTreeAt R S A i j) e).mp he
  exact ambientLabelOfFaceStarEdge_mem _ _
end SquareMaximality.Dual
