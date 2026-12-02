-- Prove2me | Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
-- name    : SquareMaximality_Dual_TappPrefixBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T15:13:49.1577+00:00
-- url     : https://prove2.me/theorems/5bf08e6f-5ec4-5e43-9c1b-82b31709e172
-- title:
--   Tapp Prefix Bounds
-- statement:
--   Definitions and structural lemmas for Tapp Prefix Bounds, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappPrefixBounds.lean

import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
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
import Theorems.hex_d4.hex_f9.Thm_SquareMaximality_Dual_card_squareScanIndices
import Theorems.hex_7f.hex_7c.Thm_SquareMaximality_Dual_card_squareScanShift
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
import Theorems.hex_09.hex_d2.Thm_SquareMaximality_Dual_spanningRestrict_empty
import Theorems.hex_79.hex_d8.Thm_SquareMaximality_Dual_spanningRestrict_univ
import Theorems.hex_f5.hex_5b.Thm_SquareMaximality_Dual_squareGridCoord_apply
import Theorems.hex_2d.hex_5d.Thm_SquareMaximality_Dual_squareScanCurrent_coord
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
import Theorems.hex_cd.hex_97.Thm_SquareMaximality_Rectangle_Spectral_pathCosineBasis_apply
import Theorems.hex_e5.hex_9d.Thm_SquareMaximality_Rectangle_Spectral_rectangleCosineBasis_apply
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
attribute [local simp] SquareMaximality.Dual.card_squareScanIndices
attribute [local simp] SquareMaximality.Dual.card_squareScanShift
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
attribute [local simp] SquareMaximality.Dual.spanningRestrict_empty
attribute [local simp] SquareMaximality.Dual.spanningRestrict_univ
attribute [local simp] SquareMaximality.Dual.squareGridCoord_apply
attribute [local simp] SquareMaximality.Dual.squareScanCurrent_coord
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
attribute [local simp] SquareMaximality.Rectangle.Spectral.pathCosineBasis_apply
attribute [local simp] SquareMaximality.Rectangle.Spectral.rectangleCosineBasis_apply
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


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
noncomputable section
def leafExtension {V : Type*} (P : SimpleGraph V) (v a : V) :
    SimpleGraph V :=
  P ⊔ SimpleGraph.edge v a
def leafFold {V : Type*} [DecidableEq V] (v a : V) (x : V) : V :=
  if x = v then a else x
theorem prefix_reachable_eq_of_le_of_adj_reachable
    {V : Type*} {S Q : SimpleGraph V} (hSQ : S ≤ Q)
    (h : ∀ x y, Q.Adj x y → S.Reachable x y) :
    S.Reachable = Q.Reachable := by
  funext x y
  apply propext
  constructor
  · exact SimpleGraph.Reachable.mono hSQ
  · rw [SimpleGraph.reachable_iff_reflTransGen,
      SimpleGraph.reachable_iff_reflTransGen]
    intro hxy
    have hlift := Relation.ReflTransGen.lift'
      (r := Q.Adj) (p := S.Adj) id (fun x y hxy ↦
        (SimpleGraph.reachable_iff_reflTransGen x y).mp (h x y hxy))
    exact hlift x y hxy
theorem prefix_isIsolated_of_le
    {V : Type*} {F P : SimpleGraph V} {v : V}
    (hFP : F ≤ P) (hv : P.IsIsolated v) : F.IsIsolated v := by
  intro w hvw
  exact hv w (hFP hvw)
theorem prefix_edge_le_of_adj
    {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    SimpleGraph.edge x y ≤ G :=
  (SimpleGraph.edge_le_iff G).mpr (Or.inr hxy)
theorem prefix_adj_endpoint_of_edge_adj
    {V : Type*} {G : SimpleGraph V} {v a x y : V}
    (hG : G.Adj x y) (hEdge : (SimpleGraph.edge v a).Adj x y) :
    G.Adj v a := by
  rcases (SimpleGraph.edge_adj v a x y).mp hEdge with
    ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · exact hG
  · exact hG.symm
theorem prefix_reachable_fold_leafExtension
    {V : Type*} [DecidableEq V] {P : SimpleGraph V} {v a x y : V}
    (hva : v ≠ a) (hv : P.IsIsolated v)
    (hxy : (leafExtension P v a).Reachable x y) :
    P.Reachable (leafFold v a x) (leafFold v a y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy ⊢
  exact hxy.lift' (leafFold v a) fun p q hpq ↦ by
    rw [leafExtension, SimpleGraph.sup_adj] at hpq
    rcases hpq with hpq | hpq
    · have hpv : p ≠ v := fun hpv ↦ hv q (hpv ▸ hpq)
      have hqv : q ≠ v := fun hqv ↦ hv p (hqv ▸ hpq.symm)
      exact (SimpleGraph.reachable_iff_reflTransGen _ _).mp <| by
        simpa [leafFold, hpv, hqv] using hpq.reachable
    · rw [SimpleGraph.edge_adj] at hpq
      rcases hpq with ⟨hpv, hqa⟩ | ⟨hpa, hqv⟩
      · rw [hpv, hqa]
        simpa [Function.onFun, leafFold, hva, hva.symm] using
          (Relation.ReflTransGen.refl : Relation.ReflTransGen P.Adj a a)
      · rw [hpa, hqv]
        simpa [Function.onFun, leafFold, hva, hva.symm] using
          (Relation.ReflTransGen.refl : Relation.ReflTransGen P.Adj a a)
theorem prefix_leaf_edge_mem
    {V : Type*} {P : SimpleGraph V} {v a : V}
    (hva : v ≠ a) (hv : P.IsIsolated v)
    (T : SpanningForestType (leafExtension P v a)) :
    T.1.Adj v a := by
  by_contra hnot
  have hTiso : T.1.IsIsolated v := by
    intro x hvx
    have hQvx := T.2.1 hvx
    rcases hQvx with hPvx | hvax
    · exact hv x hPvx
    · exact hnot (prefix_adj_endpoint_of_edge_adj hvx hvax)
  have hQva : (leafExtension P v a).Reachable v a := by
    apply SimpleGraph.Adj.reachable
    apply Or.inr
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hva⟩
  have hTva : T.1.Reachable v a := by
    rw [T.2.2.2]
    exact hQva
  exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hva
    hTiso.neighborSet_eq_empty) hTva
theorem prefix_leaf_reconstruct
    {V : Type*} {P : SimpleGraph V} {v a : V}
    (T : SpanningForestType (leafExtension P v a))
    (hva : T.1.Adj v a) :
    T.1 = (T.1 ⊓ P) ⊔ SimpleGraph.edge v a := by
  calc
    T.1 = T.1 ⊓ leafExtension P v a :=
      (inf_eq_left.mpr T.2.1).symm
    _ = (T.1 ⊓ P) ⊔ (T.1 ⊓ SimpleGraph.edge v a) := by
      simp only [leafExtension, inf_sup_left]
    _ = (T.1 ⊓ P) ⊔ SimpleGraph.edge v a := by
      rw [inf_eq_right.mpr (prefix_edge_le_of_adj hva)]
theorem prefix_restrict_leaf_extension
    {V : Type*} {F P : SimpleGraph V} {v a : V}
    (hFP : F ≤ P) (hv : P.IsIsolated v) :
    (F ⊔ SimpleGraph.edge v a) ⊓ P = F := by
  ext x y
  constructor
  · intro hxy
    rcases hxy.1 with hFxy | hvaxy
    · exact hFxy
    · exact (hv a (prefix_adj_endpoint_of_edge_adj hxy.2 hvaxy)).elim
  · intro hFxy
    exact ⟨Or.inl hFxy, hFP hFxy⟩
noncomputable def prefix_leafForestExtension
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a : V}
    (hva : v ≠ a) (hv : P.IsIsolated v) :
    SpanningForestType P → SpanningForestType (leafExtension P v a) :=
  fun F ↦ by
    let S := F.1 ⊔ SimpleGraph.edge v a
    have hFiso : F.1.IsIsolated v := prefix_isIsolated_of_le F.2.1 hv
    have hnreach : ¬ F.1.Reachable v a :=
      SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hva
        hFiso.neighborSet_eq_empty
    have hSle : S ≤ leafExtension P v a :=
      sup_le (F.2.1.trans le_sup_left) le_sup_right
    refine ⟨S, hSle, F.2.2.1.sup_edge_of_not_reachable hnreach, ?_⟩
    apply prefix_reachable_eq_of_le_of_adj_reachable hSle
    intro x y hxy
    rcases hxy with hPxy | hvaxy
    · have hFxy : F.1.Reachable x y := by
        rw [F.2.2.2]
        exact hPxy.reachable
      exact hFxy.mono le_sup_left
    · exact (show S.Adj x y from Or.inr hvaxy).reachable
noncomputable def prefix_leafForestRestriction
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a : V}
    (hva : v ≠ a) (hv : P.IsIsolated v) :
    SpanningForestType (leafExtension P v a) → SpanningForestType P :=
  fun T ↦ by
    classical
    let R := T.1 ⊓ P
    have hRiso : R.IsIsolated v := prefix_isIsolated_of_le inf_le_right hv
    have hleaf : T.1.Adj v a := prefix_leaf_edge_mem hva hv T
    have hreconstruct : T.1 = R ⊔ SimpleGraph.edge v a :=
      prefix_leaf_reconstruct T hleaf
    refine ⟨R, inf_le_right, T.2.2.1.anti inf_le_left, ?_⟩
    apply prefix_reachable_eq_of_le_of_adj_reachable inf_le_right
    intro x y hPxy
    have hxv : x ≠ v := fun hxv ↦ hv y (hxv ▸ hPxy)
    have hyv : y ≠ v := fun hyv ↦ hv x (hyv ▸ hPxy.symm)
    have hTxy : T.1.Reachable x y := by
      rw [T.2.2.2]
      exact (show (leafExtension P v a).Adj x y from Or.inl hPxy).reachable
    rw [hreconstruct] at hTxy
    have hfold := prefix_reachable_fold_leafExtension hva hRiso hTxy
    simpa [R, leafExtension, leafFold, hxv, hyv] using hfold
noncomputable def prefix_leafForestEquiv
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a : V}
    (hva : v ≠ a) (hv : P.IsIsolated v) :
    SpanningForestType P ≃ SpanningForestType (leafExtension P v a) where
  toFun := prefix_leafForestExtension hva hv
  invFun := prefix_leafForestRestriction hva hv
  left_inv := by
    intro F
    apply Subtype.ext
    exact prefix_restrict_leaf_extension F.2.1 hv
  right_inv := by
    intro T
    apply Subtype.ext
    exact (prefix_leaf_reconstruct T (prefix_leaf_edge_mem hva hv T)).symm
end
end Dual
end SquareMaximality


