-- Prove2me | solution 1 for SquareMaximality.Dual.halfPlaneWindowGraph_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:25:16.379135+00:00
-- url     : https://prove2.me/submissions/0d67bf11-f4a9-46e4-bbfc-1c2105dbde17

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_ea.hex_4e.Thm_SquareMaximality_Boundary_closedPlacementCount_odd
import Theorems.hex_b9.hex_d5.Thm_SquareMaximality_Boundary_det_fourIminusAdjacency_empty
import Theorems.hex_79.hex_8c.Thm_SquareMaximality_Boundary_faceGraph_adj_iff
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_77.hex_46.Thm_SquareMaximality_Boundary_mem_interiorComponent
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_cb.hex_1c.Thm_SquareMaximality_Boundary_mem_walkMeetingStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
import Theorems.hex_1c.hex_78.Thm_SquareMaximality_Dual_card_boundedFace
import Theorems.hex_d1.hex_df.Thm_SquareMaximality_Dual_card_encodedPrimalVacancies
import Theorems.hex_30.hex_03.Thm_SquareMaximality_Dual_card_horizontalEdge
import Theorems.hex_a5.hex_96.Thm_SquareMaximality_Dual_card_rectangleDualVertex
import Theorems.hex_bb.hex_dd.Thm_SquareMaximality_Dual_card_rectangleEdge
import Theorems.hex_ff.hex_99.Thm_SquareMaximality_Dual_card_toPrimalVertices
import Theorems.hex_2d.hex_f4.Thm_SquareMaximality_Dual_card_verticalEdge
import Theorems.hex_95.hex_01.Thm_SquareMaximality_Dual_dualEdgeGraph_adj_iff
import Theorems.hex_76.hex_3d.Thm_SquareMaximality_Dual_edgeSetLabeledGraph_toSimpleGraph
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
import Theorems.hex_09.hex_d2.Thm_SquareMaximality_Dual_spanningRestrict_empty
import Theorems.hex_79.hex_d8.Thm_SquareMaximality_Dual_spanningRestrict_univ
import Theorems.hex_7e.hex_b5.Thm_SquareMaximality_Dual_vacancyDualEdges_empty
import Theorems.hex_1d.hex_03.Thm_SquareMaximality_Dual_verticalLeft_eq_none_iff
import Theorems.hex_73.hex_cc.Thm_SquareMaximality_Dual_verticalRight_eq_none_iff
import Theorems.hex_e1.hex_2e.Thm_SquareMaximality_Dual_wordsPrefixGraph_card
import Theorems.hex_f6.hex_38.Thm_SquareMaximality_Dual_wordsPrefixGraph_zero
import Theorems.hex_dd.hex_dc.Thm_SquareMaximality_Dual_wordsPrefixVertices_card
import Theorems.hex_3f.hex_d7.Thm_SquareMaximality_Dual_wordsPrefixVertices_zero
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
attribute [local simp] SquareMaximality.Boundary.closedPlacementCount_odd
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
attribute [local simp] SquareMaximality.Boundary.mem_walkMeetingStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply
attribute [local simp] SquareMaximality.Dual.card_boundedFace
attribute [local simp] SquareMaximality.Dual.card_encodedPrimalVacancies
attribute [local simp] SquareMaximality.Dual.card_horizontalEdge
attribute [local simp] SquareMaximality.Dual.card_rectangleDualVertex
attribute [local simp] SquareMaximality.Dual.card_rectangleEdge
attribute [local simp] SquareMaximality.Dual.card_toPrimalVertices
attribute [local simp] SquareMaximality.Dual.card_verticalEdge
attribute [local simp] SquareMaximality.Dual.dualEdgeGraph_adj_iff
attribute [local simp] SquareMaximality.Dual.edgeSetLabeledGraph_toSimpleGraph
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
attribute [local simp] SquareMaximality.Dual.spanningRestrict_empty
attribute [local simp] SquareMaximality.Dual.spanningRestrict_univ
attribute [local simp] SquareMaximality.Dual.vacancyDualEdges_empty
attribute [local simp] SquareMaximality.Dual.verticalLeft_eq_none_iff
attribute [local simp] SquareMaximality.Dual.verticalRight_eq_none_iff
attribute [local simp] SquareMaximality.Dual.wordsPrefixGraph_card
attribute [local simp] SquareMaximality.Dual.wordsPrefixGraph_zero
attribute [local simp] SquareMaximality.Dual.wordsPrefixVertices_card
attribute [local simp] SquareMaximality.Dual.wordsPrefixVertices_zero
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
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace InjectiveGraphHom
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
end InjectiveGraphHom
private theorem faceGraph_reachable_horizontal_le
    (S : Finset Boundary.LatticePoint) (y x x' : ℕ) (hxx' : x ≤ x')
    (hmem : ∀ t, x ≤ t → t ≤ x' → (t, y) ∈ S) :
    (Boundary.faceGraph S).Reachable
      ⟨(x, y), hmem x le_rfl hxx'⟩
      ⟨(x', y), hmem x' hxx' le_rfl⟩ := by
  induction x', hxx' using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.refl _
  | succ n hxn ih =>
      have hmem' : ∀ t, x ≤ t → t ≤ n → (t, y) ∈ S :=
        fun t hxt htn ↦ hmem t hxt (htn.trans (Nat.le_succ n))
      have hr := ih hmem'
      have hnmem : (n, y) ∈ S := hmem n hxn (Nat.le_succ n)
      have hsnmem : (n + 1, y) ∈ S :=
        hmem (n + 1) (hxn.trans (Nat.le_succ n)) le_rfl
      have hadj : (Boundary.faceGraph S).Adj
          ⟨(n, y), hnmem⟩ ⟨(n + 1, y), hsnmem⟩ := by
        apply (Boundary.faceLattice_adj_iff_step _ _).mpr
        simp [Boundary.latticePointToPoint,
          SquareMaximality.ClosedWalk.Step.vector_east,
          SquareMaximality.ClosedWalk.Step.vector_west,
          SquareMaximality.ClosedWalk.Step.vector_north,
          SquareMaximality.ClosedWalk.Step.vector_south]
      exact hr.trans hadj.reachable
private theorem faceGraph_reachable_horizontal
    (S : Finset Boundary.LatticePoint) (y x x' : ℕ)
    (hmem : ∀ t, min x x' ≤ t → t ≤ max x x' → (t, y) ∈ S) :
    (Boundary.faceGraph S).Reachable
      ⟨(x, y), hmem x (min_le_left _ _) (le_max_left _ _)⟩
      ⟨(x', y), hmem x' (min_le_right _ _) (le_max_right _ _)⟩ := by
  rcases le_total x x' with hxx' | hx'x
  · have hm : ∀ t, x ≤ t → t ≤ x' → (t, y) ∈ S := by
      intro t hxt htx'
      apply hmem t
      · simpa [min_eq_left hxx'] using hxt
      · simpa [max_eq_right hxx'] using htx'
    have hr := faceGraph_reachable_horizontal_le S y x x' hxx' hm
    exact hr
  · have hm : ∀ t, x' ≤ t → t ≤ x → (t, y) ∈ S := by
      intro t hx't htx
      apply hmem t
      · simpa [min_eq_right hx'x] using hx't
      · simpa [max_eq_left hx'x] using htx
    have hr := (faceGraph_reachable_horizontal_le S y x' x hx'x hm).symm
    exact hr
private theorem faceGraph_reachable_vertical_le
    (S : Finset Boundary.LatticePoint) (x y y' : ℕ) (hyy' : y ≤ y')
    (hmem : ∀ t, y ≤ t → t ≤ y' → (x, t) ∈ S) :
    (Boundary.faceGraph S).Reachable
      ⟨(x, y), hmem y le_rfl hyy'⟩
      ⟨(x, y'), hmem y' hyy' le_rfl⟩ := by
  induction y', hyy' using Nat.le_induction with
  | base => exact SimpleGraph.Reachable.refl _
  | succ n hyn ih =>
      have hmem' : ∀ t, y ≤ t → t ≤ n → (x, t) ∈ S :=
        fun t hyt htn ↦ hmem t hyt (htn.trans (Nat.le_succ n))
      have hr := ih hmem'
      have hnmem : (x, n) ∈ S := hmem n hyn (Nat.le_succ n)
      have hsnmem : (x, n + 1) ∈ S :=
        hmem (n + 1) (hyn.trans (Nat.le_succ n)) le_rfl
      have hadj : (Boundary.faceGraph S).Adj
          ⟨(x, n), hnmem⟩ ⟨(x, n + 1), hsnmem⟩ := by
        apply (Boundary.faceLattice_adj_iff_step _ _).mpr
        simp [Boundary.latticePointToPoint,
          SquareMaximality.ClosedWalk.Step.vector_east,
          SquareMaximality.ClosedWalk.Step.vector_west,
          SquareMaximality.ClosedWalk.Step.vector_north,
          SquareMaximality.ClosedWalk.Step.vector_south]
      exact hr.trans hadj.reachable
private theorem wordsOnPageKey_lt_se_iff
    (z w : Boundary.LatticePoint) :
    wordsOnPageKey w < wordsOnPageKey (z.1 + 1, z.2) ↔
      z.2 < w.2 ∨ (w.2 = z.2 ∧ w.1 ≤ z.1) := by
  rw [wordsOnPageKey, wordsOnPageKey, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (hrow | ⟨hrow, hxrow⟩)
    · left
      omega
    · right
      constructor <;> omega
  · rintro (hrow | ⟨hrow, hxrow⟩)
    · left
      omega
    · right
      constructor <;> omega
end Dual
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    (z : Boundary.LatticePoint) (X Y : ℕ)
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) :
    (halfPlaneWindowGraph z X Y).Connected := by
  let sw := halfPlaneWindowSW z X Y (by omega) (by omega)
  letI : Nonempty {w // w ∈ halfPlaneWindowVertices z X Y} := ⟨sw⟩
  apply SimpleGraph.Connected.mk
  intro u v
  have reach_sw (q : {w // w ∈ halfPlaneWindowVertices z X Y}) :
      (halfPlaneWindowGraph z X Y).Reachable q sw := by
    let qx := q.1.1
    let qy := q.1.2
    have hqmem := mem_halfPlaneWindowVertices.mp q.2
    have hqxX : qx < X := hqmem.1
    have hqyY : qy < Y := hqmem.2.1
    have hshape : z.2 < qy ∨ (qy = z.2 ∧ qx ≤ z.1) :=
      (wordsOnPageKey_lt_se_iff z q.1).mp hqmem.2.2
    rcases hshape with hqy | ⟨hqy, hqx⟩
    · have hy1 : z.2 + 1 ≤ qy := by omega
      have hv := (faceGraph_reachable_vertical_le
        (halfPlaneWindowVertices z X Y) qx (z.2 + 1) qy hy1 (by
          intro t hlow thigh
          apply mem_halfPlaneWindowVertices.mpr
          refine ⟨hqxX, by omega, ?_⟩
          apply (wordsOnPageKey_lt_se_iff z (qx, t)).mpr
          left
          omega)).symm
      have hh := faceGraph_reachable_horizontal
        (halfPlaneWindowVertices z X Y) (z.2 + 1) qx z.1 (by
          intro t hmin hmax
          apply mem_halfPlaneWindowVertices.mpr
          refine ⟨by omega, by omega, ?_⟩
          apply (wordsOnPageKey_lt_se_iff z (t, z.2 + 1)).mpr
          left
          omega)
      have hs : (halfPlaneWindowGraph z X Y).Adj
          ⟨(z.1, z.2 + 1), by
            apply mem_halfPlaneWindowVertices.mpr
            refine ⟨by omega, by omega, ?_⟩
            apply (wordsOnPageKey_lt_se_iff z (z.1, z.2 + 1)).mpr
            left
            omega⟩ sw := by
        change Boundary.faceLattice.Adj (z.1, z.2 + 1) z
        apply (Boundary.faceLattice_adj_iff_step _ _).mpr
        simp [Boundary.latticePointToPoint,
          SquareMaximality.ClosedWalk.Step.vector_east,
          SquareMaximality.ClosedWalk.Step.vector_west,
          SquareMaximality.ClosedWalk.Step.vector_north,
          SquareMaximality.ClosedWalk.Step.vector_south]
      exact hv.trans (hh.trans hs.reachable)
    · have hr := faceGraph_reachable_horizontal
        (halfPlaneWindowVertices z X Y) z.2 qx z.1 (by
          intro t hmin hmax
          apply mem_halfPlaneWindowVertices.mpr
          refine ⟨by omega, by omega, ?_⟩
          apply (wordsOnPageKey_lt_se_iff z (t, z.2)).mpr
          right
          exact ⟨rfl, by omega⟩)
      have hq : q.1 = (qx, z.2) := by
        apply Prod.ext
        · rfl
        · exact hqy
      have hsw : sw.1 = z := by rfl
      convert hr using 1
      · exact Subtype.ext hq
      · exact Subtype.ext hsw
  exact (reach_sw u).trans (reach_sw v).symm
end SquareMaximality.Dual
