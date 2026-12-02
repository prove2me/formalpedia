-- Prove2me | solution 1 for SquareMaximality.Dual.interiorDeletionNatural_reaches_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:34:49.648186+00:00
-- url     : https://prove2.me/submissions/917f400e-998a-47b3-81af-aa7850a30a2e

import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_b9.hex_d5.Thm_SquareMaximality_Boundary_det_fourIminusAdjacency_empty
import Theorems.hex_c4.hex_e1.Thm_SquareMaximality_Boundary_exists_occupied_in_row
import Theorems.hex_79.hex_8c.Thm_SquareMaximality_Boundary_faceGraph_adj_iff
import Theorems.hex_68.hex_0a.Thm_SquareMaximality_Boundary_interiorComponent_subset_interiorVacancies
import Theorems.hex_7a.hex_24.Thm_SquareMaximality_Boundary_interiorVacancies_subset
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_77.hex_46.Thm_SquareMaximality_Boundary_mem_interiorComponent
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_1c.hex_78.Thm_SquareMaximality_Dual_card_boundedFace
import Theorems.hex_d1.hex_df.Thm_SquareMaximality_Dual_card_encodedPrimalVacancies
import Theorems.hex_30.hex_03.Thm_SquareMaximality_Dual_card_horizontalEdge
import Theorems.hex_a5.hex_96.Thm_SquareMaximality_Dual_card_rectangleDualVertex
import Theorems.hex_bb.hex_dd.Thm_SquareMaximality_Dual_card_rectangleEdge
import Theorems.hex_ff.hex_99.Thm_SquareMaximality_Dual_card_toPrimalVertices
import Theorems.hex_2d.hex_f4.Thm_SquareMaximality_Dual_card_verticalEdge
import Theorems.hex_95.hex_01.Thm_SquareMaximality_Dual_dualEdgeGraph_adj_iff
import Theorems.hex_43.hex_7c.Thm_SquareMaximality_Dual_finGridEquiv_apply
import Theorems.hex_d6.hex_a1.Thm_SquareMaximality_Dual_finPoint_finGridEquiv_symm
import Theorems.hex_01.hex_d6.Thm_SquareMaximality_Dual_horizontalAbove_eq_none_iff
import Theorems.hex_58.hex_fb.Thm_SquareMaximality_Dual_horizontalBelow_eq_none_iff
import Theorems.hex_e8.hex_30.Thm_SquareMaximality_Dual_mem_canonicalBoundaryPrimal
import Theorems.hex_2b.hex_94.Thm_SquareMaximality_Dual_mem_canonicalInteriorPrimal
import Theorems.hex_3d.hex_e0.Thm_SquareMaximality_Dual_mem_encodedPrimalVacancies
import Theorems.hex_cd.hex_ec.Thm_SquareMaximality_Dual_mem_toPrimalVertices
import Theorems.hex_de.hex_9e.Thm_SquareMaximality_Dual_mem_vacancyDualEdges
import Theorems.hex_4e.hex_56.Thm_SquareMaximality_Dual_rectangleDual_horizontal_ends
import Theorems.hex_78.hex_ec.Thm_SquareMaximality_Dual_rectangleDual_vertical_ends
import Theorems.hex_7e.hex_b5.Thm_SquareMaximality_Dual_vacancyDualEdges_empty
import Theorems.hex_1d.hex_03.Thm_SquareMaximality_Dual_verticalLeft_eq_none_iff
import Theorems.hex_73.hex_cc.Thm_SquareMaximality_Dual_verticalRight_eq_none_iff
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_87.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_card_spanningTrees
import Theorems.hex_cb.hex_c9.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_empty
import Theorems.hex_72.hex_3a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contractWithLoops_ends
import Theorems.hex_bb.hex_15.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contract_edge_coe_not_loop
import Theorems.hex_f1.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_adjacencyMultiplicity
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_19.hex_f8.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_degree
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_a4.hex_1e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_laplacian
import Theorems.hex_fe.hex_35.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_reducedLaplacian
import Theorems.hex_db.hex_d5.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_spanningTreeCount
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
import Theorems.hex_60.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_diagonal
import Theorems.hex_22.hex_c1.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mapVertices_ends
import Theorems.hex_64.hex_11.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mapVertices_isLink
import Theorems.hex_0d.hex_38.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mem_unionEdgeBlocks
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_0a.hex_5a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_spanningTreesContaining_empty
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.det_fourIminusAdjacency_empty
attribute [local simp] SquareMaximality.Boundary.faceGraph_adj_iff
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_interiorComponent
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.Dual.card_boundedFace
attribute [local simp] SquareMaximality.Dual.card_encodedPrimalVacancies
attribute [local simp] SquareMaximality.Dual.card_horizontalEdge
attribute [local simp] SquareMaximality.Dual.card_rectangleDualVertex
attribute [local simp] SquareMaximality.Dual.card_rectangleEdge
attribute [local simp] SquareMaximality.Dual.card_toPrimalVertices
attribute [local simp] SquareMaximality.Dual.card_verticalEdge
attribute [local simp] SquareMaximality.Dual.dualEdgeGraph_adj_iff
attribute [local simp] SquareMaximality.Dual.finGridEquiv_apply
attribute [local simp] SquareMaximality.Dual.finPoint_finGridEquiv_symm
attribute [local simp] SquareMaximality.Dual.horizontalAbove_eq_none_iff
attribute [local simp] SquareMaximality.Dual.horizontalBelow_eq_none_iff
attribute [local simp] SquareMaximality.Dual.mem_canonicalBoundaryPrimal
attribute [local simp] SquareMaximality.Dual.mem_canonicalInteriorPrimal
attribute [local simp] SquareMaximality.Dual.mem_encodedPrimalVacancies
attribute [local simp] SquareMaximality.Dual.mem_toPrimalVertices
attribute [local simp] SquareMaximality.Dual.mem_vacancyDualEdges
attribute [local simp] SquareMaximality.Dual.rectangleDual_horizontal_ends
attribute [local simp] SquareMaximality.Dual.rectangleDual_vertical_ends
attribute [local simp] SquareMaximality.Dual.vacancyDualEdges_empty
attribute [local simp] SquareMaximality.Dual.verticalLeft_eq_none_iff
attribute [local simp] SquareMaximality.Dual.verticalRight_eq_none_iff
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.card_spanningTrees
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_empty
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.contractWithLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.contract_edge_coe_not_loop
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_adjacencyMultiplicity
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_degree
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_laplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_reducedLaplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mem_unionEdgeBlocks
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.spanningTreesContaining_empty
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


section
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open Multigraph
private theorem neighbor_mem_interiorDeletion
    {R S : ℕ} {A : Finset Point}
    {i : Fin (Boundary.canonicalInteriorCount R S A)}
    (p : InteriorDeletionNaturalVertex R S A i)
    (hpCore : p.1 ∉ Boundary.encodedOccupiedCore R S A)
    {u : Boundary.LatticePoint} (huGrid : u ∈ Boundary.grid R S)
    (hpu : Boundary.KingAdjacent p.1 u) :
    u ∈ interiorDeletionNaturalVertices R S A i := by
  classical
  let V := Boundary.canonicalVacancies R S A
  let c := (Boundary.canonicalInteriorEquiv R S A).symm i
  have hpD := Finset.mem_sdiff.mp p.2
  have hpBounds := Boundary.mem_grid.mp hpD.1
  have hpNotA : Boundary.ofNatPoint p.1 ∉ A := by
    intro hpA
    exact hpCore (Boundary.mem_encodedOccupiedCore.mpr
      ⟨hpBounds.1, hpBounds.2, hpA⟩)
  have hpV : p.1 ∈ V :=
    Boundary.mem_encodedVacancies.mpr
      ⟨hpBounds.1, hpBounds.2, hpNotA⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨huGrid, ?_⟩
  intro huC
  have huV : u ∈ V :=
    Boundary.interiorVacancies_subset R S _
      (Boundary.interiorComponent_subset_interiorVacancies R S V c huC)
  have hpClass : (Boundary.kingGraph V).connectedComponentMk ⟨p.1, hpV⟩ = c.1 := by
    have huClass := (Boundary.mem_interiorComponent.mp huC).2
    have hadj : (Boundary.kingGraph V).Adj ⟨p.1, hpV⟩ ⟨u, huV⟩ :=
      (Boundary.kingGraph_adj_iff _ _).mpr hpu
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans huClass
  exact hpD.2 (Boundary.mem_interiorComponent.mpr ⟨hpV, hpClass⟩)
private theorem interiorDeletion_reaches_core_target
    {R S : ℕ} {A : Finset Point}
    {i : Fin (Boundary.canonicalInteriorCount R S A)}
    (p : InteriorDeletionNaturalVertex R S A i)
    (q : Boundary.EncodedCoreVertex R S A)
    (hy : p.1.2 = q.1.2)
    (hpCore : p.1 ∉ Boundary.encodedOccupiedCore R S A) :
    ∃ c : Boundary.EncodedCoreVertex R S A,
      (interiorDeletionNaturalGraph R S A i).Reachable p
        (coreToInteriorDeletion R S A i c) := by
  induction hd : Nat.dist p.1.1 q.1.1 using Nat.strong_induction_on generalizing p with
  | h d ih =>
      have hpqX : p.1.1 ≠ q.1.1 := by
        intro heq
        apply hpCore
        have hpq : p.1 = q.1 := Prod.ext heq hy
        exact hpq.symm ▸ q.2
      rcases lt_or_gt_of_ne hpqX with hright | hleft
      · let uv : Boundary.LatticePoint := (p.1.1 + 1, p.1.2)
        have hpGrid := Boundary.mem_grid.mp (Finset.mem_sdiff.mp p.2).1
        have hqGrid := Boundary.mem_grid.mp
          (Boundary.encodedOccupiedCore_subset_boundaryOccupied R S A q.2 |>
            Finset.mem_sdiff.mp |>.1)
        have huGrid : uv ∈ Boundary.grid R S := by
          apply Boundary.mem_grid.mpr
          exact ⟨by dsimp [uv]; omega, by simpa [uv] using hpGrid.2⟩
        have hking : Boundary.KingAdjacent p.1 uv := by
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            have := congrArg Prod.fst heq
            simp [uv] at this
          · simp [uv, Nat.dist]
          · simp [uv, Nat.dist]
        have huD := neighbor_mem_interiorDeletion p hpCore huGrid hking
        let u : InteriorDeletionNaturalVertex R S A i := ⟨uv, huD⟩
        have hpu : (interiorDeletionNaturalGraph R S A i).Adj p u := by
          change Boundary.natManhattanDist p.1 u.1 = 1
          simp [u, uv, Boundary.natManhattanDist, Nat.dist]
        by_cases huCore : uv ∈ Boundary.encodedOccupiedCore R S A
        · let c : Boundary.EncodedCoreVertex R S A := ⟨uv, huCore⟩
          refine ⟨c, hpu.reachable.trans ?_⟩
          have huc : u = coreToInteriorDeletion R S A i c := by
            apply Subtype.ext
            rfl
          rw [huc]
        · have hdistlt : Nat.dist u.1.1 q.1.1 < d := by
            have hle : u.1.1 ≤ q.1.1 := by simp [u, uv]; omega
            rw [Nat.dist_eq_sub_of_le (Nat.le_of_lt hright)] at hd
            rw [Nat.dist_eq_sub_of_le hle]
            simp [u, uv] at hle ⊢
            omega
          have huy : u.1.2 = q.1.2 := by simpa [u, uv] using hy
          rcases ih _ hdistlt u huy huCore rfl with ⟨c, huc⟩
          exact ⟨c, hpu.reachable.trans huc⟩

      · let uv : Boundary.LatticePoint := (p.1.1 - 1, p.1.2)
        have hpGrid := Boundary.mem_grid.mp (Finset.mem_sdiff.mp p.2).1
        have huGrid : uv ∈ Boundary.grid R S := by
          apply Boundary.mem_grid.mpr
          exact ⟨by dsimp [uv]; omega, by simpa [uv] using hpGrid.2⟩
        have hking : Boundary.KingAdjacent p.1 uv := by
          have hpPos : 0 < p.1.1 := by omega
          refine ⟨?_, ?_, ?_⟩
          · intro heq
            have := congrArg Prod.fst heq
            simp [uv] at this
            omega
          · simp [uv, Nat.dist]
            omega
          · simp [uv, Nat.dist]
        have huD := neighbor_mem_interiorDeletion p hpCore huGrid hking
        let u : InteriorDeletionNaturalVertex R S A i := ⟨uv, huD⟩
        have hpu : (interiorDeletionNaturalGraph R S A i).Adj p u := by
          change Boundary.natManhattanDist p.1 u.1 = 1
          simp [u, uv, Boundary.natManhattanDist, Nat.dist]
          omega
        by_cases huCore : uv ∈ Boundary.encodedOccupiedCore R S A
        · let c : Boundary.EncodedCoreVertex R S A := ⟨uv, huCore⟩
          refine ⟨c, hpu.reachable.trans ?_⟩
          have huc : u = coreToInteriorDeletion R S A i c := by
            apply Subtype.ext
            rfl
          rw [huc]
        · have hdistlt : Nat.dist u.1.1 q.1.1 < d := by
            have hle : q.1.1 ≤ u.1.1 := by simp [u, uv]; omega
            rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_lt hleft)] at hd
            rw [Nat.dist_eq_sub_of_le_right hle]
            simp [u, uv] at hle ⊢
            omega
          have huy : u.1.2 = q.1.2 := by simpa [u, uv] using hy
          rcases ih _ hdistlt u huy huCore rfl with ⟨c, huc⟩
          exact ⟨c, hpu.reachable.trans huc⟩
end Dual
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (p : InteriorDeletionNaturalVertex R S A i) :
    ∃ c : Boundary.EncodedCoreVertex R S A,
      (interiorDeletionNaturalGraph R S A i).Reachable p
        (coreToInteriorDeletion R S A i c) := by
  classical
  by_cases hpCore : p.1 ∈ Boundary.encodedOccupiedCore R S A
  · let c : Boundary.EncodedCoreVertex R S A := ⟨p.1, hpCore⟩
    refine ⟨c, ?_⟩
    have hpc : p = coreToInteriorDeletion R S A i c := by
      apply Subtype.ext
      rfl
    rw [hpc]
  · have hpGrid := Boundary.mem_grid.mp (Finset.mem_sdiff.mp p.2).1
    rcases Boundary.exists_occupied_in_row hHull hconn hpGrid.2 with
      ⟨x, hxR, hxA⟩
    have hqCore : (x, p.1.2) ∈ Boundary.encodedOccupiedCore R S A :=
      Boundary.mem_encodedOccupiedCore.mpr ⟨hxR, hpGrid.2, hxA⟩
    let q : Boundary.EncodedCoreVertex R S A := ⟨(x, p.1.2), hqCore⟩
    exact interiorDeletion_reaches_core_target p q rfl hpCore
end SquareMaximality.Dual
