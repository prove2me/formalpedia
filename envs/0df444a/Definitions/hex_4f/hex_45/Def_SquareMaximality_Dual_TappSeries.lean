-- Prove2me | Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
-- name    : SquareMaximality_Dual_TappSeries
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:17:20.872972+00:00
-- url     : https://prove2.me/theorems/4f455370-6521-5a2f-8cb7-bd0d465e7cd4
-- title:
--   Tapp Series
-- statement:
--   Definitions and structural lemmas for Tapp Series, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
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


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open scoped BigOperators
def seriesExtension {V : Type*} (P : SimpleGraph V) (v a b : V) :
    SimpleGraph V :=
  P ⊔ SimpleGraph.edge v a ⊔ SimpleGraph.edge v b
def foldVertex {V : Type*} [DecidableEq V] (v a : V) (x : V) : V :=
  if x = v then a else x
theorem reachable_eq_of_le_of_adj_reachable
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
theorem reachable_of_adj_reachable
    {V : Type*} {G H : SimpleGraph V}
    (h : ∀ x y, G.Adj x y → H.Reachable x y) :
    G.Reachable ≤ H.Reachable := by
  intro x y hxy
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have hlift := Relation.ReflTransGen.lift'
    (r := G.Adj) (p := H.Adj) id (fun p q hpq ↦
      (SimpleGraph.reachable_iff_reflTransGen p q).mp (h p q hpq))
  exact hlift x y hxy
theorem reachable_fold_sup_edge
    {V : Type*} [DecidableEq V] {P : SimpleGraph V} {v a x y : V}
    (hva : v ≠ a) (hv : P.IsIsolated v)
    (hxy : (P ⊔ SimpleGraph.edge v a).Reachable x y) :
    P.Reachable (foldVertex v a x) (foldVertex v a y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy ⊢
  exact hxy.lift' (foldVertex v a) fun p q hpq ↦ by
    rw [SimpleGraph.sup_adj] at hpq
    rcases hpq with hpq | hpq
    · have hpv : p ≠ v := fun hpv ↦ hv q (hpv ▸ hpq)
      have hqv : q ≠ v := fun hqv ↦ hv p (hqv ▸ hpq.symm)
      exact (SimpleGraph.reachable_iff_reflTransGen _ _).mp <| by
        simpa [foldVertex, hpv, hqv] using hpq.reachable
    · rw [SimpleGraph.edge_adj] at hpq
      rcases hpq with ⟨hpv, hqa⟩ | ⟨hpa, hqv⟩
      · rw [hpv, hqa]
        simpa [Function.onFun, foldVertex, hva, hva.symm] using
          (Relation.ReflTransGen.refl :
            Relation.ReflTransGen P.Adj a a)
      · rw [hpa, hqv]
        simpa [Function.onFun, foldVertex, hva, hva.symm] using
          (Relation.ReflTransGen.refl :
            Relation.ReflTransGen P.Adj a a)
theorem reachable_replace_edge_by_series
    {V : Type*} {F : SimpleGraph V} {v a b x y : V}
    (hva : v ≠ a) (hvb : v ≠ b)
    (hxy : (F ⊔ SimpleGraph.edge a b).Reachable x y) :
    (seriesExtension F v a b).Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy ⊢
  have habSeries : (seriesExtension F v a b).Reachable a b := by
    have hav : (seriesExtension F v a b).Adj a v := by
      simp only [seriesExtension, SimpleGraph.sup_adj]
      left
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inr ⟨rfl, rfl⟩, hva.symm⟩
    have hvb' : (seriesExtension F v a b).Adj v b := by
      simp only [seriesExtension, SimpleGraph.sup_adj]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hvb⟩
    exact hav.reachable.trans hvb'.reachable
  have hlift := Relation.ReflTransGen.lift'
    (r := (F ⊔ SimpleGraph.edge a b).Adj)
    (p := (seriesExtension F v a b).Adj) id (fun p q hpq ↦ by
      rw [SimpleGraph.sup_adj] at hpq
      rcases hpq with hFpq | habpq
      · exact (SimpleGraph.reachable_iff_reflTransGen _ _).mp <|
          (show (seriesExtension F v a b).Adj p q by
            simp only [seriesExtension, SimpleGraph.sup_adj]
            exact Or.inl (Or.inl hFpq)).reachable
      · rw [SimpleGraph.edge_adj] at habpq
        rcases habpq with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact (SimpleGraph.reachable_iff_reflTransGen _ _).mp habSeries
        · exact (SimpleGraph.reachable_iff_reflTransGen _ _).mp habSeries.symm)
  exact hlift x y hxy
theorem reachable_fold_seriesExtension
    {V : Type*} [DecidableEq V] {F : SimpleGraph V} {v a b x y : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : F.IsIsolated v)
    (hxy : (seriesExtension F v a b).Reachable x y) :
    (F ⊔ SimpleGraph.edge a b).Reachable
      (foldVertex v a x) (foldVertex v a y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy ⊢
  have hlift := Relation.ReflTransGen.lift'
    (r := (seriesExtension F v a b).Adj)
    (p := (F ⊔ SimpleGraph.edge a b).Adj) (foldVertex v a)
    (fun p q hpq ↦ by
      simp only [seriesExtension, SimpleGraph.sup_adj] at hpq
      rcases hpq with (hFpq | hvapq) | hvbpq
      · have hpv : p ≠ v := fun hpv ↦ hv q (hpv ▸ hFpq)
        have hqv : q ≠ v := fun hqv ↦ hv p (hqv ▸ hFpq.symm)
        apply (SimpleGraph.reachable_iff_reflTransGen _ _).mp
        simpa [foldVertex, hpv, hqv] using
          (show (F ⊔ SimpleGraph.edge a b).Adj p q by
            exact Or.inl hFpq).reachable
      · rw [SimpleGraph.edge_adj] at hvapq
        rcases hvapq with ⟨⟨hpv, hqa⟩ | ⟨hpa, hqv⟩, _⟩
        · rw [hpv, hqa]
          simpa [Function.onFun, foldVertex, hva, hva.symm] using
            (Relation.ReflTransGen.refl :
              Relation.ReflTransGen (F ⊔ SimpleGraph.edge a b).Adj a a)
        · rw [hpa, hqv]
          simpa [Function.onFun, foldVertex, hva, hva.symm] using
            (Relation.ReflTransGen.refl :
              Relation.ReflTransGen (F ⊔ SimpleGraph.edge a b).Adj a a)
      · rw [SimpleGraph.edge_adj] at hvbpq
        rcases hvbpq with ⟨⟨hpv, hqb⟩ | ⟨hpb, hqv⟩, _⟩
        · rw [hpv, hqb]
          apply (SimpleGraph.reachable_iff_reflTransGen _ _).mp
          simpa [Function.onFun, foldVertex, hva, hvb, hvb.symm] using
            (show (F ⊔ SimpleGraph.edge a b).Adj a b by
              apply Or.inr
              rw [SimpleGraph.edge_adj]
              exact ⟨Or.inl ⟨rfl, rfl⟩, hab⟩).reachable
        · rw [hpb, hqv]
          apply (SimpleGraph.reachable_iff_reflTransGen _ _).mp
          simpa [Function.onFun, foldVertex, hva, hvb, hvb.symm] using
            (show (F ⊔ SimpleGraph.edge a b).Adj b a by
              apply Or.inr
              rw [SimpleGraph.edge_adj]
              exact ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩).reachable)
  exact hlift x y hxy
def IsABTwoForest {V : Type*} (P F : SimpleGraph V) (a b : V) : Prop :=
  F ≤ P ∧ F.IsAcyclic ∧ ¬ F.Reachable a b ∧
    (F ⊔ SimpleGraph.edge a b).Reachable = P.Reachable
abbrev ABTwoForestType {V : Type*} (P : SimpleGraph V) (a b : V) :=
  {F : SimpleGraph V // IsABTwoForest P F a b}
noncomputable def abTwoForestCount {V : Type*} [Finite V]
    (P : SimpleGraph V) (a b : V) : ℕ :=
  Nat.card (ABTwoForestType P a b)
noncomputable def twoForestResistance {V : Type*} [Finite V]
    (P : SimpleGraph V) (a b : V) : ℝ :=
  (abTwoForestCount P a b : ℝ) / spanningForestCount P
@[simp] theorem seriesExtension_swap {V : Type*} (P : SimpleGraph V)
    (v a b : V) :
    seriesExtension P v b a = seriesExtension P v a b := by
  simp only [seriesExtension]
  ac_rfl
theorem isIsolated_of_le
    {V : Type*} {F P : SimpleGraph V} {v : V}
    (hFP : F ≤ P) (hv : P.IsIsolated v) : F.IsIsolated v := by
  intro w hvw
  exact hv w (hFP hvw)
theorem edge_le_of_adj
    {V : Type*} {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y) :
    SimpleGraph.edge x y ≤ G :=
  (SimpleGraph.edge_le_iff G).mpr (Or.inr hxy)
theorem inf_edge_eq_bot_of_not_adj
    {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : ¬ G.Adj x y) :
    G ⊓ SimpleGraph.edge x y = ⊥ := by
  apply le_antisymm
  · intro p q hpq
    rcases (SimpleGraph.edge_adj x y p q).mp hpq.2 with
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact (hxy hpq.1).elim
    · exact (hxy hpq.1.symm).elim
  · exact bot_le
theorem spanningForest_reconstruct
    {V : Type*} {P : SimpleGraph V} {v a b : V}
    (T : SpanningForestType (seriesExtension P v a b)) :
    T.1 = (T.1 ⊓ P) ⊔ (T.1 ⊓ SimpleGraph.edge v a) ⊔
      (T.1 ⊓ SimpleGraph.edge v b) := by
  calc
    T.1 = T.1 ⊓ seriesExtension P v a b :=
      (inf_eq_left.mpr T.2.1).symm
    _ = (T.1 ⊓ P) ⊔ (T.1 ⊓ SimpleGraph.edge v a) ⊔
        (T.1 ⊓ SimpleGraph.edge v b) := by
      simp only [seriesExtension, inf_sup_left]
theorem spanningForest_reconstruct_left
    {V : Type*} {P : SimpleGraph V} {v a b : V}
    (T : SpanningForestType (seriesExtension P v a b))
    (hva : T.1.Adj v a) (hvb : ¬ T.1.Adj v b) :
    T.1 = (T.1 ⊓ P) ⊔ SimpleGraph.edge v a := by
  calc
    T.1 = (T.1 ⊓ P) ⊔ (T.1 ⊓ SimpleGraph.edge v a) ⊔
        (T.1 ⊓ SimpleGraph.edge v b) := spanningForest_reconstruct T
    _ = (T.1 ⊓ P) ⊔ SimpleGraph.edge v a := by
      rw [inf_eq_right.mpr (edge_le_of_adj hva),
        inf_edge_eq_bot_of_not_adj hvb, sup_bot_eq]
theorem spanningForest_reconstruct_right
    {V : Type*} {P : SimpleGraph V} {v a b : V}
    (T : SpanningForestType (seriesExtension P v a b))
    (hva : ¬ T.1.Adj v a) (hvb : T.1.Adj v b) :
    T.1 = (T.1 ⊓ P) ⊔ SimpleGraph.edge v b := by
  calc
    T.1 = (T.1 ⊓ P) ⊔ (T.1 ⊓ SimpleGraph.edge v a) ⊔
        (T.1 ⊓ SimpleGraph.edge v b) := spanningForest_reconstruct T
    _ = (T.1 ⊓ P) ⊔ SimpleGraph.edge v b := by
      rw [inf_edge_eq_bot_of_not_adj hva, sup_bot_eq,
        inf_eq_right.mpr (edge_le_of_adj hvb)]
theorem spanningForest_reconstruct_both
    {V : Type*} {P : SimpleGraph V} {v a b : V}
    (T : SpanningForestType (seriesExtension P v a b))
    (hva : T.1.Adj v a) (hvb : T.1.Adj v b) :
    T.1 = seriesExtension (T.1 ⊓ P) v a b := by
  calc
    T.1 = (T.1 ⊓ P) ⊔ (T.1 ⊓ SimpleGraph.edge v a) ⊔
        (T.1 ⊓ SimpleGraph.edge v b) := spanningForest_reconstruct T
    _ = seriesExtension (T.1 ⊓ P) v a b := by
      rw [inf_eq_right.mpr (edge_le_of_adj hva),
        inf_eq_right.mpr (edge_le_of_adj hvb)]
      rfl
theorem adj_endpoint_of_edge_adj
    {V : Type*} {G : SimpleGraph V} {v a x y : V}
    (hG : G.Adj x y) (hEdge : (SimpleGraph.edge v a).Adj x y) :
    G.Adj v a := by
  rcases (SimpleGraph.edge_adj v a x y).mp hEdge with
    ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · exact hG
  · exact hG.symm
theorem spanningForest_has_incident_edge
    {V : Type*} {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hv : P.IsIsolated v)
    (T : SpanningForestType (seriesExtension P v a b)) :
    T.1.Adj v a ∨ T.1.Adj v b := by
  by_contra hnone
  push Not at hnone
  have hTiso : T.1.IsIsolated v := by
    intro x hvx
    have hQvx := T.2.1 hvx
    simp only [seriesExtension, SimpleGraph.sup_adj] at hQvx
    rcases hQvx with (hPvx | hvax) | hvbx
    · exact hv x hPvx
    · exact hnone.1 (adj_endpoint_of_edge_adj hvx hvax)
    · exact hnone.2 (adj_endpoint_of_edge_adj hvx hvbx)
  have hQva : (seriesExtension P v a b).Reachable v a := by
    apply SimpleGraph.Adj.reachable
    simp only [seriesExtension, SimpleGraph.sup_adj]
    left
    right
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl, rfl⟩, hva⟩
  have hTva : T.1.Reachable v a := by
    rw [T.2.2.2]
    exact hQva
  exact (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hva
    hTiso.neighborSet_eq_empty) hTva
noncomputable def spanningForestSingleRestrictionAux
    {V : Type*} [Fintype V] {P Q : SimpleGraph V} {v c : V}
    (hvc : v ≠ c) (hv : P.IsIsolated v) (hPQ : P ≤ Q)
    (T : SpanningForestType Q)
    (hreconstruct : T.1 = (T.1 ⊓ P) ⊔ SimpleGraph.edge v c) :
    SpanningForestType P := by
  classical
  let R := T.1 ⊓ P
  have hRiso : R.IsIsolated v := isIsolated_of_le inf_le_right hv
  refine ⟨R, inf_le_right, T.2.2.1.anti inf_le_left, ?_⟩
  apply reachable_eq_of_le_of_adj_reachable inf_le_right
  intro x y hPxy
  have hxv : x ≠ v := fun hxv ↦ hv y (hxv ▸ hPxy)
  have hyv : y ≠ v := fun hyv ↦ hv x (hyv ▸ hPxy.symm)
  have hTxy : T.1.Reachable x y := by
    rw [T.2.2.2]
    exact (hPQ hPxy).reachable
  rw [hreconstruct] at hTxy
  have hfold := reachable_fold_sup_edge hvc hRiso hTxy
  simpa [R, foldVertex, hxv, hyv] using hfold
noncomputable def spanningForestLeftRestriction
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hv : P.IsIsolated v)
    (T : SpanningForestType (seriesExtension P v a b))
    (hTa : T.1.Adj v a) (hTb : ¬ T.1.Adj v b) :
    SpanningForestType P :=
  spanningForestSingleRestrictionAux hva hv
    (le_sup_left.trans le_sup_left) T
    (spanningForest_reconstruct_left T hTa hTb)
noncomputable def spanningForestRightRestriction
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hvb : v ≠ b) (hv : P.IsIsolated v)
    (T : SpanningForestType (seriesExtension P v a b))
    (hTa : ¬ T.1.Adj v a) (hTb : T.1.Adj v b) :
    SpanningForestType P :=
  spanningForestSingleRestrictionAux hvb hv
    (le_sup_left.trans le_sup_left) T
    (spanningForest_reconstruct_right T hTa hTb)
noncomputable def spanningForestDoubleRestriction
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b)
    (T : SpanningForestType (seriesExtension P v a b))
    (hTa : T.1.Adj v a) (hTb : T.1.Adj v b) :
    ABTwoForestType P a b := by
  classical
  let R := T.1 ⊓ P
  let S₁ := R ⊔ SimpleGraph.edge v a
  have hRiso : R.IsIsolated v := isIsolated_of_le inf_le_right hv
  have hreconstruct : T.1 = seriesExtension R v a b :=
    spanningForest_reconstruct_both T hTa hTb
  have hnRab : ¬ R.Reachable a b := by
    intro hRab
    have hvaS₁ : S₁.Reachable v a := by
      apply SimpleGraph.Adj.reachable
      simp only [S₁, SimpleGraph.sup_adj]
      right
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hva⟩
    have habS₁ : S₁.Reachable a b :=
      SimpleGraph.Reachable.mono le_sup_left hRab
    have hvbS₁ : S₁.Reachable v b := hvaS₁.trans habS₁
    have hS₁notAdj : ¬ S₁.Adj v b := by
      intro hAdj
      simp only [S₁, SimpleGraph.sup_adj] at hAdj
      rcases hAdj with hRvb | hvab
      · exact hRiso b hRvb
      · rcases (SimpleGraph.edge_adj v a v b).mp hvab with
          ⟨⟨_, hab'⟩ | ⟨hva', _⟩, _⟩
        · exact hab hab'.symm
        · exact hva hva'
    have hTacyclic : (S₁ ⊔ SimpleGraph.edge v b).IsAcyclic := by
      simpa [hreconstruct, seriesExtension, S₁] using T.2.2.1
    have hcriterion :=
      (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff
        (G := S₁) (u := v) (v := b)).mp hTacyclic
    rcases hcriterion.2 hvbS₁ with hvbEq | hvbAdj
    · exact hvb hvbEq
    · exact hS₁notAdj hvbAdj
  have hreach : (R ⊔ SimpleGraph.edge a b).Reachable = P.Reachable := by
    apply le_antisymm
    · apply reachable_of_adj_reachable
      intro x y hxy
      simp only [SimpleGraph.sup_adj] at hxy
      rcases hxy with hRxy | habxy
      · exact (show P.Adj x y from hRxy.2).reachable
      · rcases (SimpleGraph.edge_adj a b x y).mp habxy with
          ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact hPab
        · exact hPab.symm
    · apply reachable_of_adj_reachable
      intro x y hPxy
      have hxv : x ≠ v := fun hxv ↦ hv y (hxv ▸ hPxy)
      have hyv : y ≠ v := fun hyv ↦ hv x (hyv ▸ hPxy.symm)
      have hTxy : T.1.Reachable x y := by
        rw [T.2.2.2]
        exact (show (seriesExtension P v a b).Adj x y by
          simp only [seriesExtension, SimpleGraph.sup_adj]
          exact Or.inl (Or.inl hPxy)).reachable
      rw [hreconstruct] at hTxy
      have hfold := reachable_fold_seriesExtension hva hvb hab hRiso hTxy
      simpa [foldVertex, hxv, hyv] using hfold
  exact ⟨R, inf_le_right, T.2.2.1.anti inf_le_left, hnRab, hreach⟩
noncomputable def spanningForestSingleExtension
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hv : P.IsIsolated v) (hab : P.Reachable a b) :
    SpanningForestType P → SpanningForestType (seriesExtension P v a b) :=
  fun F ↦ by
    let S := F.1 ⊔ SimpleGraph.edge v a
    have hFiso : F.1.IsIsolated v := isIsolated_of_le F.2.1 hv
    have hnreach : ¬ F.1.Reachable v a :=
      SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hva
        hFiso.neighborSet_eq_empty
    refine ⟨S, ?_, F.2.2.1.sup_edge_of_not_reachable hnreach, ?_⟩
    · exact sup_le
        (F.2.1.trans (le_sup_left.trans le_sup_left))
        (le_sup_right.trans le_sup_left)
    · apply reachable_eq_of_le_of_adj_reachable
        (sup_le
          (F.2.1.trans (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left))
      intro x y hxy
      simp only [SimpleGraph.sup_adj] at hxy
      rcases hxy with (hPxy | hvaxy) | hvbxy
      · have hFxy : F.1.Reachable x y := by
          rw [F.2.2.2]
          exact hPxy.reachable
        exact hFxy.mono le_sup_left
      · exact (show S.Adj x y from Or.inr hvaxy).reachable
      · have hvaS : S.Reachable v a := by
          apply SimpleGraph.Adj.reachable
          simp only [S, SimpleGraph.sup_adj]
          right
          rw [SimpleGraph.edge_adj]
          exact ⟨Or.inl ⟨rfl, rfl⟩, hva⟩
        have habS : S.Reachable a b := by
          apply SimpleGraph.Reachable.mono le_sup_left
          rw [F.2.2.2]
          exact hab
        rw [SimpleGraph.edge_adj] at hvbxy
        rcases hvbxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvaS.trans habS
        · exact habS.symm.trans hvaS.symm
noncomputable def spanningForestLeftExtension
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hv : P.IsIsolated v) (hab : P.Reachable a b) :
    SpanningForestType P → SpanningForestType (seriesExtension P v a b) :=
  spanningForestSingleExtension hva hv hab
noncomputable def spanningForestRightExtension
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hvb : v ≠ b) (hv : P.IsIsolated v) (hab : P.Reachable a b) :
    SpanningForestType P → SpanningForestType (seriesExtension P v a b) :=
  fun F ↦ by
    let S := F.1 ⊔ SimpleGraph.edge v b
    have hFiso : F.1.IsIsolated v := isIsolated_of_le F.2.1 hv
    have hnreach : ¬ F.1.Reachable v b :=
      SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hvb
        hFiso.neighborSet_eq_empty
    have hSle : S ≤ seriesExtension P v a b :=
      sup_le (F.2.1.trans (le_sup_left.trans le_sup_left)) le_sup_right
    refine ⟨S, hSle, F.2.2.1.sup_edge_of_not_reachable hnreach, ?_⟩
    apply reachable_eq_of_le_of_adj_reachable hSle
    intro x y hxy
    simp only [seriesExtension, SimpleGraph.sup_adj] at hxy
    rcases hxy with (hPxy | hvaxy) | hvbxy
    · have hFxy : F.1.Reachable x y := by
        rw [F.2.2.2]
        exact hPxy.reachable
      exact hFxy.mono le_sup_left
    · have hvbS : S.Reachable v b := by
        apply SimpleGraph.Adj.reachable
        simp only [S, SimpleGraph.sup_adj]
        right
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hvb⟩
      have hbaS : S.Reachable b a := by
        apply SimpleGraph.Reachable.mono le_sup_left
        rw [F.2.2.2]
        exact hab.symm
      rw [SimpleGraph.edge_adj] at hvaxy
      rcases hvaxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvbS.trans hbaS
      · exact hbaS.symm.trans hvbS.symm
    · exact (show S.Adj x y from Or.inr hvbxy).reachable
noncomputable def spanningForestDoubleExtension
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b)
    (hv : P.IsIsolated v) :
    ABTwoForestType P a b → SpanningForestType (seriesExtension P v a b) :=
  fun F ↦ by
    classical
    let S₁ := F.1 ⊔ SimpleGraph.edge v a
    let S := seriesExtension F.1 v a b
    have hFiso : F.1.IsIsolated v := isIsolated_of_le F.2.1 hv
    have hnva : ¬ F.1.Reachable v a :=
      SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hva
        hFiso.neighborSet_eq_empty
    have hnS₁b : ¬ S₁.Reachable v b := by
      intro hreach
      have hfold := reachable_fold_sup_edge hva hFiso hreach
      have habF : F.1.Reachable a b := by
        simpa [S₁, foldVertex, hva, hvb, hvb.symm] using hfold
      exact F.2.2.2.1 habF
    have hSacyclic : S.IsAcyclic := by
      exact (F.2.2.1.sup_edge_of_not_reachable hnva).sup_edge_of_not_reachable
        hnS₁b
    have hSle : S ≤ seriesExtension P v a b := by
      exact sup_le
        (sup_le
          (F.2.1.trans (le_sup_left.trans le_sup_left))
          (le_sup_right.trans le_sup_left))
        le_sup_right
    refine ⟨S, hSle, hSacyclic, ?_⟩
    · apply reachable_eq_of_le_of_adj_reachable hSle
      intro x y hxy
      simp only [seriesExtension, SimpleGraph.sup_adj] at hxy
      rcases hxy with (hPxy | hvaxy) | hvbxy
      · have hFab : (F.1 ⊔ SimpleGraph.edge a b).Reachable x y := by
          rw [F.2.2.2.2]
          exact hPxy.reachable
        exact reachable_replace_edge_by_series hva hvb hFab
      · exact (show S.Adj x y by
          simp only [S, seriesExtension, SimpleGraph.sup_adj]
          exact Or.inl (Or.inr hvaxy)).reachable
      · exact (show S.Adj x y by
          simp only [S, seriesExtension, SimpleGraph.sup_adj]
          exact Or.inr hvbxy).reachable
@[simp] theorem spanningForestLeftExtension_val
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hv : P.IsIsolated v) (hPab : P.Reachable a b)
    (F : SpanningForestType P) :
    (spanningForestLeftExtension hva hv hPab F).1 =
      F.1 ⊔ SimpleGraph.edge v a := rfl
@[simp] theorem spanningForestRightExtension_val
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hvb : v ≠ b) (hv : P.IsIsolated v) (hPab : P.Reachable a b)
    (F : SpanningForestType P) :
  (spanningForestRightExtension hvb hv hPab F).1 =
      F.1 ⊔ SimpleGraph.edge v b := by
  rfl
@[simp] theorem spanningForestDoubleExtension_val
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hv : P.IsIsolated v)
    (F : ABTwoForestType P a b) :
    (spanningForestDoubleExtension hva hvb hv F).1 =
      seriesExtension F.1 v a b := rfl
@[simp] theorem spanningForestLeftRestriction_val
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hv : P.IsIsolated v)
    (T : SpanningForestType (seriesExtension P v a b))
    (hTa : T.1.Adj v a) (hTb : ¬ T.1.Adj v b) :
    (spanningForestLeftRestriction hva hv T hTa hTb).1 = T.1 ⊓ P := rfl
@[simp] theorem spanningForestRightRestriction_val
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hvb : v ≠ b) (hv : P.IsIsolated v)
    (T : SpanningForestType (seriesExtension P v a b))
    (hTa : ¬ T.1.Adj v a) (hTb : T.1.Adj v b) :
    (spanningForestRightRestriction hvb hv T hTa hTb).1 = T.1 ⊓ P := rfl
@[simp] theorem spanningForestDoubleRestriction_val
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b)
    (T : SpanningForestType (seriesExtension P v a b))
    (hTa : T.1.Adj v a) (hTb : T.1.Adj v b) :
    (spanningForestDoubleRestriction hva hvb hab hv hPab T hTa hTb).1 =
      T.1 ⊓ P := rfl
theorem restrict_single_extension
    {V : Type*} {F P : SimpleGraph V} {v a : V}
    (hFP : F ≤ P) (hv : P.IsIsolated v) :
    (F ⊔ SimpleGraph.edge v a) ⊓ P = F := by
  ext x y
  constructor
  · intro hxy
    rcases hxy.1 with hFxy | hvaxy
    · exact hFxy
    · exact (hv a (adj_endpoint_of_edge_adj hxy.2 hvaxy)).elim
  · intro hFxy
    exact ⟨Or.inl hFxy, hFP hFxy⟩
theorem restrict_double_extension
    {V : Type*} {F P : SimpleGraph V} {v a b : V}
    (hFP : F ≤ P) (hv : P.IsIsolated v) :
    seriesExtension F v a b ⊓ P = F := by
  ext x y
  constructor
  · intro hxy
    simp only [seriesExtension] at hxy
    rcases hxy.1 with (hFxy | hvaxy) | hvbxy
    · exact hFxy
    · exact (hv a (adj_endpoint_of_edge_adj hxy.2 hvaxy)).elim
    · exact (hv b (adj_endpoint_of_edge_adj hxy.2 hvbxy)).elim
  · intro hFxy
    exact ⟨Or.inl (Or.inl hFxy), hFP hFxy⟩
theorem leftExtension_adj_left
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hv : P.IsIsolated v) (hPab : P.Reachable a b)
    (F : SpanningForestType P) :
    (spanningForestLeftExtension hva hv hPab F).1.Adj v a := by
  rw [spanningForestLeftExtension_val]
  apply Or.inr
  rw [SimpleGraph.edge_adj]
  exact ⟨Or.inl ⟨rfl, rfl⟩, hva⟩
theorem leftExtension_not_adj_right
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b)
    (F : SpanningForestType P) :
    ¬ (spanningForestLeftExtension hva hv hPab F).1.Adj v b := by
  rw [spanningForestLeftExtension_val]
  intro hvbAdj
  rcases hvbAdj with hFvb | hvab
  · exact hv b (F.2.1 hFvb)
  · rcases (SimpleGraph.edge_adj v a v b).mp hvab with
      ⟨⟨_, hba⟩ | ⟨hav, _⟩, _⟩
    · exact hab hba.symm
    · exact hva hav
theorem rightExtension_not_adj_left
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b)
    (F : SpanningForestType P) :
    ¬ (spanningForestRightExtension hvb hv hPab F).1.Adj v a := by
  rw [spanningForestRightExtension_val]
  intro hvaAdj
  rcases hvaAdj with hFva | hvba
  · exact hv a (F.2.1 hFva)
  · rcases (SimpleGraph.edge_adj v b v a).mp hvba with
      ⟨⟨_, hab'⟩ | ⟨hvb', _⟩, _⟩
    · exact hab hab'
    · exact hvb hvb'
theorem rightExtension_adj_right
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hvb : v ≠ b) (hv : P.IsIsolated v) (hPab : P.Reachable a b)
    (F : SpanningForestType P) :
    (spanningForestRightExtension hvb hv hPab F).1.Adj v b := by
  rw [spanningForestRightExtension_val]
  apply Or.inr
  rw [SimpleGraph.edge_adj]
  exact ⟨Or.inl ⟨rfl, rfl⟩, hvb⟩
theorem doubleExtension_adj_left
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hv : P.IsIsolated v)
    (F : ABTwoForestType P a b) :
    (spanningForestDoubleExtension hva hvb hv F).1.Adj v a := by
  rw [spanningForestDoubleExtension_val]
  simp only [seriesExtension, SimpleGraph.sup_adj]
  left
  right
  rw [SimpleGraph.edge_adj]
  exact ⟨Or.inl ⟨rfl, rfl⟩, hva⟩
theorem doubleExtension_adj_right
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hv : P.IsIsolated v)
    (F : ABTwoForestType P a b) :
    (spanningForestDoubleExtension hva hvb hv F).1.Adj v b := by
  rw [spanningForestDoubleExtension_val]
  simp only [seriesExtension, SimpleGraph.sup_adj]
  right
  rw [SimpleGraph.edge_adj]
  exact ⟨Or.inl ⟨rfl, rfl⟩, hvb⟩
abbrev SeriesForestChoice {V : Type*} (P : SimpleGraph V)
    (a b : V) :=
  SpanningForestType P ⊕ (SpanningForestType P ⊕ ABTwoForestType P a b)
noncomputable def seriesForestEncode
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hv : P.IsIsolated v)
    (hPab : P.Reachable a b) :
    SeriesForestChoice P a b →
      SpanningForestType (seriesExtension P v a b)
  | Sum.inl F => spanningForestLeftExtension hva hv hPab F
  | Sum.inr (Sum.inl F) => spanningForestRightExtension hvb hv hPab F
  | Sum.inr (Sum.inr F) => spanningForestDoubleExtension hva hvb hv F
noncomputable def seriesForestDecode
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b) :
    SpanningForestType (seriesExtension P v a b) →
      SeriesForestChoice P a b := fun T ↦ by
  classical
  by_cases hTa : T.1.Adj v a
  · by_cases hTb : T.1.Adj v b
    · exact Sum.inr (Sum.inr
        (spanningForestDoubleRestriction hva hvb hab hv hPab T hTa hTb))
    · exact Sum.inl (spanningForestLeftRestriction hva hv T hTa hTb)
  · have hTb : T.1.Adj v b :=
      (spanningForest_has_incident_edge hva hv T).resolve_left hTa
    exact Sum.inr (Sum.inl
      (spanningForestRightRestriction hvb hv T hTa hTb))
theorem seriesForestDecode_encode
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b) :
    Function.LeftInverse
      (seriesForestDecode hva hvb hab hv hPab)
      (seriesForestEncode hva hvb hv hPab) := by
  intro choice
  rcases choice with F | F
  · have hTa := leftExtension_adj_left hva hv hPab F
    have hTb := leftExtension_not_adj_right hva hab hv hPab F
    dsimp only [seriesForestEncode, seriesForestDecode]
    rw [dif_pos hTa, dif_neg hTb]
    apply congrArg Sum.inl
    apply Subtype.ext
    rw [spanningForestLeftRestriction_val,
      spanningForestLeftExtension_val,
      restrict_single_extension F.2.1 hv]
  · rcases F with F | F
    · have hTa := rightExtension_not_adj_left hvb hab hv hPab F
      have hTb := rightExtension_adj_right hvb hv hPab F
      dsimp only [seriesForestEncode, seriesForestDecode]
      rw [dif_neg hTa]
      apply congrArg (Sum.inr ∘ Sum.inl)
      apply Subtype.ext
      rw [spanningForestRightRestriction_val,
        spanningForestRightExtension_val,
        restrict_single_extension F.2.1 hv]
    · have hTa := doubleExtension_adj_left hva hvb hv F
      have hTb := doubleExtension_adj_right hva hvb hv F
      dsimp only [seriesForestEncode, seriesForestDecode]
      rw [dif_pos hTa, dif_pos hTb]
      apply congrArg (Sum.inr ∘ Sum.inr)
      apply Subtype.ext
      rw [spanningForestDoubleRestriction_val,
        spanningForestDoubleExtension_val,
        restrict_double_extension F.2.1 hv]
theorem seriesForestEncode_decode
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b) :
    Function.RightInverse
      (seriesForestDecode hva hvb hab hv hPab)
      (seriesForestEncode hva hvb hv hPab) := by
  intro T
  classical
  by_cases hTa : T.1.Adj v a
  · by_cases hTb : T.1.Adj v b
    · simp only [seriesForestDecode, seriesForestEncode, hTa, hTb,
        dite_true]
      apply Subtype.ext
      rw [spanningForestDoubleExtension_val,
        spanningForestDoubleRestriction_val]
      exact (spanningForest_reconstruct_both T hTa hTb).symm
    · simp only [seriesForestDecode, seriesForestEncode, hTa, hTb,
        dite_true, dite_false]
      apply Subtype.ext
      rw [spanningForestLeftExtension_val,
        spanningForestLeftRestriction_val]
      exact (spanningForest_reconstruct_left T hTa hTb).symm
  · have hTb : T.1.Adj v b :=
      (spanningForest_has_incident_edge hva hv T).resolve_left hTa
    simp only [seriesForestDecode, seriesForestEncode, hTa, hTb,
      dite_true, dite_false]
    apply Subtype.ext
    rw [spanningForestRightExtension_val,
      spanningForestRightRestriction_val]
    exact (spanningForest_reconstruct_right T hTa hTb).symm
noncomputable def seriesForestEquiv
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a b : V}
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hv : P.IsIsolated v) (hPab : P.Reachable a b) :
    SeriesForestChoice P a b ≃
      SpanningForestType (seriesExtension P v a b) where
  toFun := seriesForestEncode hva hvb hv hPab
  invFun := seriesForestDecode hva hvb hab hv hPab
  left_inv := seriesForestDecode_encode hva hvb hab hv hPab
  right_inv := seriesForestEncode_decode hva hvb hab hv hPab
noncomputable def unitSquareSWVertex
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) : V :=
  Classical.choose (ContainsUnitSquare.exists_vertex_of_corner
    (w := z) h ⟨by omega, by omega, by omega, by omega⟩)
noncomputable def unitSquareNECornerVertex
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) : V :=
  Classical.choose (ContainsUnitSquare.exists_vertex_of_corner
    (w := (z.1 + 1, z.2 + 1)) h
      ⟨by omega, by omega, by omega, by omega⟩)
noncomputable def unitSquareNWCornerVertex
    {V : Type*} {G : SimpleGraph V}
    {coord : V ↪ Boundary.LatticePoint} {z : Boundary.LatticePoint}
    (h : ContainsUnitSquare G coord z) : V :=
  Classical.choose (ContainsUnitSquare.exists_vertex_of_corner
    (w := (z.1, z.2 + 1)) h
      ⟨by omega, by omega, by omega, by omega⟩)
def HalfPlaneTwoForestResistanceBound (κ : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (z : Boundary.LatticePoint),
    ∀ (_hLattice : G ≤ Boundary.faceLattice.comap coord)
      (hsquare : ContainsUnitSquare G coord z)
      (_hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
        (z.1 + 1, z.2)),
    Real.exp κ - 2 ≤
      twoForestResistance (wordsPrefixGraph G coord k)
        (unitSquareSWVertex hsquare)
        (unitSquareNECornerVertex hsquare)
end Dual
end SquareMaximality


