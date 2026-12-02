-- Prove2me | Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
-- name    : SquareMaximality_Dual_Rayleigh
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T13:22:03.080628+00:00
-- url     : https://prove2.me/theorems/aa486bf7-3e50-503f-8b5f-4f63659b2c02
-- title:
--   Rayleigh
-- statement:
--   Definitions and structural lemmas for Rayleigh, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import Theorems.hex_2c.hex_2d.Thm_SquareMaximality_IsRectHull_nonempty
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


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
def simpleEdgeLabeledGraph {V : Type*} (G : SimpleGraph V) :
    LabeledMultigraph V G.edgeSet where
  ends e := e.1
@[simp] theorem simpleEdgeLabeledGraph_ends
    {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (simpleEdgeLabeledGraph G).ends e = e.1 := rfl
@[simp] theorem simpleEdgeLabeledGraph_toSimpleGraph
    {V : Type*} (G : SimpleGraph V) :
    (simpleEdgeLabeledGraph G).toSimpleGraph = G := by
  ext u v
  constructor
  · rintro ⟨_hne, e, he⟩
    rw [← SimpleGraph.mem_edgeSet, ← he]
    exact e.2
  · intro huv
    refine ⟨huv.ne, ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr huv⟩, rfl⟩
def rayleighReducedLaplacian
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) :
    Matrix {v : V // v ≠ root} {v : V // v ≠ root} ℝ :=
  reducedLapMatrix G root
theorem edge_le_of_adj'
    {V : Type*} {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    SimpleGraph.edge a b ≤ G :=
  (SimpleGraph.edge_le_iff G).mpr (Or.inr hab)
theorem inf_edge_eq_bot_of_not_adj'
    {V : Type*} {G : SimpleGraph V} {a b : V}
    (hab : ¬G.Adj a b) :
    G ⊓ SimpleGraph.edge a b = ⊥ := by
  apply le_antisymm
  · intro u v huv
    rcases (SimpleGraph.edge_adj a b u v).mp huv.2 with
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact (hab huv.1).elim
    · exact (hab huv.1.symm).elim
  · exact bot_le
theorem addedEdgeTree_reconstruct
    {V : Type*} {G : SimpleGraph V} {a b : V}
    (T : SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b))
    (hTab : T.1.Adj a b) :
    T.1 = (T.1 ⊓ G) ⊔ SimpleGraph.edge a b := by
  calc
    T.1 = T.1 ⊓ (G ⊔ SimpleGraph.edge a b) :=
      (inf_eq_left.mpr T.2.1).symm
    _ = (T.1 ⊓ G) ⊔ (T.1 ⊓ SimpleGraph.edge a b) := by
      simp only [inf_sup_left]
    _ = (T.1 ⊓ G) ⊔ SimpleGraph.edge a b := by
      rw [inf_eq_right.mpr (edge_le_of_adj' hTab)]
noncomputable def addedEdgeTreeWithout_to_base
    {V : Type*} {G : SimpleGraph V} {a b : V}
    (T : SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b))
    (hTab : ¬T.1.Adj a b) : SimpleSpanningTreeType G := by
  refine ⟨T.1, ?_, T.2.2⟩
  intro u v huv
  rcases T.2.1 huv with hGuv | habuv
  · exact hGuv
  · rcases (SimpleGraph.edge_adj a b u v).mp habuv with
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact (hTab huv).elim
    · exact (hTab huv.symm).elim
noncomputable def addedEdgeTreeWith_to_twoForest
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (hnotadj : ¬G.Adj a b)
    (T : SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b))
    (hTab : T.1.Adj a b) : ABTwoForestType G a b := by
  let F := T.1 ⊓ G
  have hreconstruct : T.1 = F ⊔ SimpleGraph.edge a b :=
    addedEdgeTree_reconstruct T hTab
  have hFacyclic : F.IsAcyclic := T.2.2.isAcyclic.anti inf_le_left
  have hnreach : ¬F.Reachable a b := by
    have hcriterion := (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff
      (G := F) (u := a) (v := b)).mp (hreconstruct ▸ T.2.2.isAcyclic)
    intro hreach
    rcases hcriterion.2 hreach with heq | hadj
    · exact hab heq
    · exact hnotadj hadj.2
  refine ⟨F, inf_le_right, hFacyclic, hnreach, ?_⟩
  rw [← hreconstruct]
  apply le_antisymm
  · exact fun u v _ ↦ hG u v
  · intro u v huv
    exact T.2.2.connected u v
noncomputable def baseTree_to_addedEdgeTree
    {V : Type*} {G : SimpleGraph V} {a b : V}
    (T : SimpleSpanningTreeType G) :
    SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b) :=
  ⟨T.1, T.2.1.trans le_sup_left, T.2.2⟩
noncomputable def twoForest_to_addedEdgeTree
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (_hab : a ≠ b)
    (F : ABTwoForestType G a b) :
    SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b) := by
  let T := F.1 ⊔ SimpleGraph.edge a b
  refine ⟨T, sup_le_sup F.2.1 le_rfl, ?_⟩
  constructor
  · letI : Nonempty V := hG.nonempty
    apply SimpleGraph.Connected.mk
    intro u v
    rw [F.2.2.2.2]
    exact hG u v
  · exact F.2.2.1.sup_edge_of_not_reachable F.2.2.2.1
noncomputable def addedEdgeTreeToSum
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (hnotadj : ¬G.Adj a b)
    (T : SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b)) :
    SimpleSpanningTreeType G ⊕ ABTwoForestType G a b := by
  classical
  exact if hTab : T.1.Adj a b then
    Sum.inr (addedEdgeTreeWith_to_twoForest hG hab hnotadj T hTab)
  else Sum.inl (addedEdgeTreeWithout_to_base T hTab)
noncomputable def sumToAddedEdgeTree
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) :
    SimpleSpanningTreeType G ⊕ ABTwoForestType G a b →
      SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b)
  | Sum.inl T => baseTree_to_addedEdgeTree T
  | Sum.inr F => twoForest_to_addedEdgeTree hG hab F
theorem addedEdgeTreeToSum_of_adj
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (hnotadj : ¬G.Adj a b)
    (T : SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b))
    (hTab : T.1.Adj a b) :
    addedEdgeTreeToSum hG hab hnotadj T =
      Sum.inr (addedEdgeTreeWith_to_twoForest hG hab hnotadj T hTab) := by
  classical
  unfold addedEdgeTreeToSum
  rw [dif_pos hTab]
theorem addedEdgeTreeToSum_of_not_adj
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (hnotadj : ¬G.Adj a b)
    (T : SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b))
    (hTab : ¬T.1.Adj a b) :
    addedEdgeTreeToSum hG hab hnotadj T =
      Sum.inl (addedEdgeTreeWithout_to_base T hTab) := by
  classical
  unfold addedEdgeTreeToSum
  rw [dif_neg hTab]
@[simp] theorem sumToAddedEdgeTree_inl
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (T : SimpleSpanningTreeType G) :
    sumToAddedEdgeTree hG hab (Sum.inl T) = baseTree_to_addedEdgeTree T := rfl
@[simp] theorem sumToAddedEdgeTree_inr
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (F : ABTwoForestType G a b) :
    sumToAddedEdgeTree hG hab (Sum.inr F) =
      twoForest_to_addedEdgeTree hG hab F := rfl
@[simp] theorem baseTree_to_addedEdgeTree_coe
    {V : Type*} {G : SimpleGraph V} {a b : V}
    (T : SimpleSpanningTreeType G) :
    (baseTree_to_addedEdgeTree (a := a) (b := b) T).1 = T.1 := rfl
@[simp] theorem twoForest_to_addedEdgeTree_coe
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (F : ABTwoForestType G a b) :
    (twoForest_to_addedEdgeTree hG hab F).1 =
      F.1 ⊔ SimpleGraph.edge a b := rfl
noncomputable def addedEdgeTreeEquiv
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (hnotadj : ¬G.Adj a b) :
    SimpleSpanningTreeType (G ⊔ SimpleGraph.edge a b) ≃
      SimpleSpanningTreeType G ⊕ ABTwoForestType G a b where
  toFun := addedEdgeTreeToSum hG hab hnotadj
  invFun := sumToAddedEdgeTree hG hab
  left_inv T := by
    classical
    by_cases hTab : T.1.Adj a b
    · rw [addedEdgeTreeToSum_of_adj hG hab hnotadj T hTab,
        sumToAddedEdgeTree_inr]
      apply Subtype.ext
      exact (addedEdgeTree_reconstruct T hTab).symm
    · rw [addedEdgeTreeToSum_of_not_adj hG hab hnotadj T hTab,
        sumToAddedEdgeTree_inl]
      apply Subtype.ext
      rfl
  right_inv S := by
    classical
    rcases S with T | F
    · have hnot : ¬T.1.Adj a b := fun h ↦ hnotadj (T.2.1 h)
      rw [sumToAddedEdgeTree_inl,
        addedEdgeTreeToSum_of_not_adj hG hab hnotadj _ hnot]
      apply congrArg Sum.inl
      apply Subtype.ext
      rfl
    · have hadj : (F.1 ⊔ SimpleGraph.edge a b).Adj a b := by
        right
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
      rw [sumToAddedEdgeTree_inr,
        addedEdgeTreeToSum_of_adj hG hab hnotadj _ hadj]
      apply congrArg Sum.inr
      apply Subtype.ext
      change ((F.1 ⊔ SimpleGraph.edge a b) ⊓ G) = F.1
      rw [inf_sup_right, inf_eq_left.mpr F.2.1,
        inf_comm (SimpleGraph.edge a b) G,
        inf_edge_eq_bot_of_not_adj' hnotadj, sup_bot_eq]
def TwoForestCofactorInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (a b : V) (hab : a ≠ b) (_hnotadj : ¬G.Adj a b)
      (_hG : G.Connected),
    let L := rayleighReducedLaplacian G b
    let ai : {v : V // v ≠ b} := ⟨a, hab⟩
    (spanningForestCount G : ℝ) = L.det ∧
      (abTwoForestCount G a b : ℝ) = L.adjugate ai ai
noncomputable def adjacencyPairFinset
    {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p ↦ G.Adj p.1 p.2
noncomputable def dirichletEnergy
    {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) : ℝ := by
  classical
  exact (∑ p ∈ adjacencyPairFinset G, (f p.1 - f p.2) ^ 2) / 2
structure InjectiveGraphHom
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  toEmbedding : V ↪ W
  map_adj : ∀ {u v}, G.Adj u v → H.Adj (toEmbedding u) (toEmbedding v)
namespace InjectiveGraphHom
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
def pullback (e : InjectiveGraphHom G H) (f : W → ℝ) : V → ℝ :=
  fun v ↦ f (e.toEmbedding v)
end InjectiveGraphHom
noncomputable def dirichletObjective
    {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V)
    (f : V → ℝ) : ℝ :=
  2 * (f a - f b) - dirichletEnergy G f
def rootZeroExtend
    {V : Type*} [Fintype V] [DecidableEq V] (root : V)
    (x : {v : V // v ≠ root} → ℝ) : V → ℝ :=
  fun v ↦ if h : v ≠ root then x ⟨v, h⟩ else 0
@[simp] theorem rootZeroExtend_root
    {V : Type*} [Fintype V] [DecidableEq V] (root : V)
    (x : {v : V // v ≠ root} → ℝ) :
    rootZeroExtend root x root = 0 := by
  simp [rootZeroExtend]
@[simp] theorem rootZeroExtend_subtype
    {V : Type*} [Fintype V] [DecidableEq V] (root : V)
    (x : {v : V // v ≠ root} → ℝ) (v : {v : V // v ≠ root}) :
    rootZeroExtend root x v.1 = x v := by
  simp [rootZeroExtend, v.2]
noncomputable def effectivePotential
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) (hab : a ≠ b) : V → ℝ :=
  rootZeroExtend b
    ((rayleighReducedLaplacian G b)⁻¹ *ᵥ Pi.single ⟨a, hab⟩ 1)
noncomputable def halfPlaneWindowVertices
    (z : Boundary.LatticePoint) (X Y : ℕ) :
    Finset Boundary.LatticePoint := by
  classical
  exact (Finset.range X ×ˢ Finset.range Y).filter fun w ↦
    wordsOnPageKey w < wordsOnPageKey (z.1 + 1, z.2)
@[simp] theorem mem_halfPlaneWindowVertices
    {z w : Boundary.LatticePoint} {X Y : ℕ} :
    w ∈ halfPlaneWindowVertices z X Y ↔
      w.1 < X ∧ w.2 < Y ∧
        wordsOnPageKey w < wordsOnPageKey (z.1 + 1, z.2) := by
  classical
  simp [halfPlaneWindowVertices, and_assoc]
noncomputable abbrev halfPlaneWindowGraph
    (z : Boundary.LatticePoint) (X Y : ℕ) :=
  Boundary.faceGraph (halfPlaneWindowVertices z X Y)
theorem wordsOnPageKey_sw_lt_se (z : Boundary.LatticePoint) :
    wordsOnPageKey z < wordsOnPageKey (z.1 + 1, z.2) := by
  rw [wordsOnPageKey, wordsOnPageKey, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, by omega⟩
theorem wordsOnPageKey_ne_lt_se (z : Boundary.LatticePoint) :
    wordsOnPageKey (z.1 + 1, z.2 + 1) <
      wordsOnPageKey (z.1 + 1, z.2) := by
  rw [wordsOnPageKey, wordsOnPageKey, Prod.Lex.toLex_lt_toLex]
  left
  omega
def halfPlaneWindowSW
    (z : Boundary.LatticePoint) (X Y : ℕ)
    (hx : z.1 < X) (hy : z.2 < Y) :
    {w // w ∈ halfPlaneWindowVertices z X Y} :=
  ⟨z, mem_halfPlaneWindowVertices.mpr
    ⟨hx, hy, wordsOnPageKey_sw_lt_se z⟩⟩
def halfPlaneWindowNE
    (z : Boundary.LatticePoint) (X Y : ℕ)
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) :
    {w // w ∈ halfPlaneWindowVertices z X Y} :=
  ⟨(z.1 + 1, z.2 + 1), mem_halfPlaneWindowVertices.mpr
    ⟨hx, hy, wordsOnPageKey_ne_lt_se z⟩⟩
def CanonicalHalfPlaneMultiplierLowerBound (κ : ℝ) : Prop :=
  ∀ (z : Boundary.LatticePoint) (X Y : ℕ)
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y),
    Real.exp κ ≤
      2 + twoForestResistance (halfPlaneWindowGraph z X Y)
        (halfPlaneWindowSW z X Y (by omega) (by omega))
        (halfPlaneWindowNE z X Y hx hy)
abbrev PrefixVertex
    {V : Type*} [Fintype V] (coord : V ↪ Boundary.LatticePoint) (k : ℕ) :=
  {v : V // v ∈ wordsPrefixVertices coord k}
noncomputable def prefixVertexGraph
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ) :
    SimpleGraph (PrefixVertex coord k) := by
  classical
  exact (wordsPrefixGraph G coord k).comap Subtype.val
theorem wordsOnPageKey_lt_current_of_mem_prefix
    {V : Type*} [Fintype V] (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (v : V)
    (hv : v ∈ wordsPrefixVertices coord k) :
    wordsOnPageKey (coord v) <
      wordsOnPageKey
        (coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩)) := by
  have hvIndex :
      (wordsOnPageOrderIso coord).toEquiv.symm v < ⟨k, hk⟩ := by
    change ((wordsOnPageOrderIso coord).toEquiv.symm v).1 < k
    simpa only [wordsPrefixVertices, Finset.mem_filter, Finset.mem_univ,
      true_and] using hv
  letI : LinearOrder V := wordsOnPageLinearOrder coord
  have hvOrder :
      v < (wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩ := by
    simpa using (wordsOnPageOrderIso coord).lt_iff_lt.mpr hvIndex
  exact hvOrder
noncomputable def prefixToHalfPlaneWindow
    {V : Type} [Fintype V]
    (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2))
    (X Y : ℕ) (hX : ∀ v, (coord v).1 < X)
    (hY : ∀ v, (coord v).2 < Y) :
    PrefixVertex coord k ↪
      {w // w ∈ halfPlaneWindowVertices z X Y} where
  toFun v := ⟨coord v.1, mem_halfPlaneWindowVertices.mpr ⟨hX v.1, hY v.1, by
    have hkey := wordsOnPageKey_lt_current_of_mem_prefix
      coord k hk v.1 v.2
    rw [hcoord] at hkey
    exact hkey⟩⟩
  inj' u v huv := by
    apply Subtype.ext
    exact coord.injective (congrArg Subtype.val huv)
noncomputable def prefixGraphHomToHalfPlaneWindow
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2))
    (X Y : ℕ) (hX : ∀ v, (coord v).1 < X)
    (hY : ∀ v, (coord v).2 < Y) :
    InjectiveGraphHom (prefixVertexGraph G coord k)
      (halfPlaneWindowGraph z X Y) where
  toEmbedding := prefixToHalfPlaneWindow coord k hk z hcoord X Y hX hY
  map_adj := by
    intro u v huv
    exact hLattice huv.1
abbrev ReachableVertex
    {V : Type*} (G : SimpleGraph V) (a : V) :=
  {v : V // G.Reachable a v}
def reachableComponentGraph
    {V : Type*} (G : SimpleGraph V) (a : V) :
    SimpleGraph (ReachableVertex G a) :=
  G.comap Subtype.val
def InjectiveGraphHom.restrictReachableComponent
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : InjectiveGraphHom G H) (a : V) :
    InjectiveGraphHom (reachableComponentGraph G a) H where
  toEmbedding :=
    { toFun := fun v ↦ e.toEmbedding v.1
      inj' := fun _ _ huv ↦ Subtype.ext (e.toEmbedding.injective huv) }
  map_adj := fun huv ↦ e.map_adj huv
theorem reachable_sum_inl_iff
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (u v : V) :
    (G ⊕g H).Reachable (Sum.inl u) (Sum.inl v) ↔ G.Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen,
    SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    have project : ∀ {z : V ⊕ W},
        Relation.ReflTransGen (G ⊕g H).Adj (Sum.inl u) z →
          match z with
          | Sum.inl w => Relation.ReflTransGen G.Adj u w
          | Sum.inr _ => False := by
      intro z huz
      induction huz with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
          cases y with
          | inl y =>
              cases z with
              | inl z => exact ih.tail hyz
              | inr z => simp at hyz
          | inr y => exact ih.elim
    exact project h
  · intro h
    exact Relation.ReflTransGen.lift
      (p := (G ⊕g H).Adj) (Sum.inl : V → V ⊕ W)
      (fun _ _ hadj ↦ hadj) _ _ h
theorem reachable_sum_inr_iff
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (u v : W) :
    (G ⊕g H).Reachable (Sum.inr u) (Sum.inr v) ↔ H.Reachable u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen,
    SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    have project : ∀ {z : V ⊕ W},
        Relation.ReflTransGen (G ⊕g H).Adj (Sum.inr u) z →
          match z with
          | Sum.inl _ => False
          | Sum.inr w => Relation.ReflTransGen H.Adj u w := by
      intro z huz
      induction huz with
      | refl => exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
          cases y with
          | inl y => exact ih.elim
          | inr y =>
              cases z with
              | inl z => simp at hyz
              | inr z => exact ih.tail hyz
    exact project h
  · intro h
    exact Relation.ReflTransGen.lift
      (p := (G ⊕g H).Adj) (Sum.inr : W → V ⊕ W)
      (fun _ _ hadj ↦ hadj) _ _ h
theorem deleteEdges_sum_inl
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (G ⊕g H).deleteEdges {s(Sum.inl u, Sum.inl v)} =
      (G.deleteEdges {s(u, v)}) ⊕g H := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [SimpleGraph.deleteEdges]
theorem deleteEdges_sum_inr
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u v : W) :
    (G ⊕g H).deleteEdges {s(Sum.inr u, Sum.inr v)} =
      G ⊕g (H.deleteEdges {s(u, v)}) := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;>
    simp [SimpleGraph.deleteEdges]
theorem isAcyclic_sum
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsAcyclic) (hH : H.IsAcyclic) :
    (G ⊕g H).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
  rintro ⟨x, y⟩ hxy
  rw [SimpleGraph.mem_edgeSet] at hxy
  rcases x with x | x <;> rcases y with y | y
  · have hb := (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hG)
        ((SimpleGraph.mem_edgeSet G).mpr hxy)
    rw [SimpleGraph.isBridge_iff] at hb ⊢
    rw [deleteEdges_sum_inl]
    exact fun hr ↦ hb ((reachable_sum_inl_iff x y).mp hr)
  · simp at hxy
  · simp at hxy
  · have hb := (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hH)
        ((SimpleGraph.mem_edgeSet H).mpr hxy)
    rw [SimpleGraph.isBridge_iff] at hb ⊢
    rw [deleteEdges_sum_inr]
    exact fun hr ↦ hb ((reachable_sum_inr_iff x y).mp hr)
theorem sum_comap_eq_of_le
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph (V ⊕ W)} (hK : K ≤ G ⊕g H) :
    (K.comap (Sum.inl : V → V ⊕ W)) ⊕g
        (K.comap (Sum.inr : W → V ⊕ W)) = K := by
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · constructor
    · intro h
      simp at h
    · intro h
      have := hK h
      simp at this
  · constructor
    · intro h
      simp at h
    · intro h
      have := hK h
      simp at this
  · rfl
theorem reachable_comap_inl_iff_of_le_sum
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph (V ⊕ W)} (hK : K ≤ G ⊕g H) (u v : V) :
    (K.comap (Sum.inl : V → V ⊕ W)).Reachable u v ↔
      K.Reachable (Sum.inl u) (Sum.inl v) := by
  rw [← sum_comap_eq_of_le hK]
  exact (reachable_sum_inl_iff u v).symm
theorem reachable_comap_inr_iff_of_le_sum
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph (V ⊕ W)} (hK : K ≤ G ⊕g H) (u v : W) :
    (K.comap (Sum.inr : W → V ⊕ W)).Reachable u v ↔
      K.Reachable (Sum.inr u) (Sum.inr v) := by
  rw [← sum_comap_eq_of_le hK]
  exact (reachable_sum_inr_iff u v).symm
noncomputable def spanningForestSumEquiv
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SpanningForestType (G ⊕g H) ≃
      SpanningForestType G × SpanningForestType H where
  toFun F := by
    let FG : SimpleGraph V := F.1.comap (Sum.inl : V → V ⊕ W)
    let FH : SimpleGraph W := F.1.comap (Sum.inr : W → V ⊕ W)
    refine (⟨FG, ?_, ?_, ?_⟩, ⟨FH, ?_, ?_, ?_⟩)
    · intro u v huv
      exact F.2.1 huv
    · exact F.2.2.1.of_comap
        ⟨Sum.inl, Sum.inl_injective⟩
    · ext u v
      rw [reachable_comap_inl_iff_of_le_sum F.2.1, F.2.2.2]
      exact reachable_sum_inl_iff u v
    · intro u v huv
      exact F.2.1 huv
    · exact F.2.2.1.of_comap
        ⟨Sum.inr, Sum.inr_injective⟩
    · ext u v
      rw [reachable_comap_inr_iff_of_le_sum F.2.1, F.2.2.2]
      exact reachable_sum_inr_iff u v
  invFun F := by
    refine ⟨F.1.1 ⊕g F.2.1, ?_, ?_, ?_⟩
    · intro x y hxy
      rcases x with x | x <;> rcases y with y | y
      · exact F.1.2.1 hxy
      · simp at hxy
      · simp at hxy
      · exact F.2.2.1 hxy
    · exact isAcyclic_sum F.1.2.2.1 F.2.2.2.1
    · ext x y
      rcases x with x | x <;> rcases y with y | y
      · rw [reachable_sum_inl_iff, reachable_sum_inl_iff, F.1.2.2.2]
      · constructor
        · exact fun h ↦ (SimpleGraph.not_reachable_sum_inl_inr x y h).elim
        · exact fun h ↦ (SimpleGraph.not_reachable_sum_inl_inr x y h).elim
      · constructor
        · exact fun h ↦
            (SimpleGraph.not_reachable_sum_inl_inr y x h.symm).elim
        · exact fun h ↦
            (SimpleGraph.not_reachable_sum_inl_inr y x h.symm).elim
      · rw [reachable_sum_inr_iff, reachable_sum_inr_iff, F.2.2.2.2]
  left_inv F := by
    apply Subtype.ext
    exact sum_comap_eq_of_le F.2.1
  right_inv F := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl
theorem sup_edge_inl_sum_comap_eq
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph (V ⊕ W)} (hK : K ≤ G ⊕g H) (a b : V) :
    ((K.comap (Sum.inl : V → V ⊕ W)) ⊔ SimpleGraph.edge a b) ⊕g
        (K.comap (Sum.inr : W → V ⊕ W)) =
      K ⊔ SimpleGraph.edge (Sum.inl a) (Sum.inl b) := by
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · simp [SimpleGraph.edge]
  · have hn : ¬K.Adj (Sum.inl x) (Sum.inr y) := by
      intro h
      have := hK h
      simp at this
    simp [SimpleGraph.edge, hn]
  · have hn : ¬K.Adj (Sum.inr x) (Sum.inl y) := by
      intro h
      have := hK h
      simp at this
    simp [SimpleGraph.edge, hn]
  · simp [SimpleGraph.edge]
noncomputable def abTwoForestSumEquiv
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (a b : V) :
    ABTwoForestType (G ⊕g H) (Sum.inl a) (Sum.inl b) ≃
      ABTwoForestType G a b × SpanningForestType H where
  toFun F := by
    let FG : SimpleGraph V := F.1.comap (Sum.inl : V → V ⊕ W)
    let FH : SimpleGraph W := F.1.comap (Sum.inr : W → V ⊕ W)
    have hsup := sup_edge_inl_sum_comap_eq F.2.1 a b
    refine (⟨FG, ?_, ?_, ?_, ?_⟩, ⟨FH, ?_, ?_, ?_⟩)
    · intro u v huv
      exact F.2.1 huv
    · exact F.2.2.1.of_comap ⟨Sum.inl, Sum.inl_injective⟩
    · intro hab
      exact F.2.2.2.1 ((reachable_comap_inl_iff_of_le_sum F.2.1 a b).mp hab)
    · ext u v
      have hdecomp :
          ((FG ⊔ SimpleGraph.edge a b) ⊕g FH).Reachable
              (Sum.inl u) (Sum.inl v) ↔
            (F.1 ⊔ SimpleGraph.edge (Sum.inl a) (Sum.inl b)).Reachable
              (Sum.inl u) (Sum.inl v) := by rw [hsup]
      rw [← reachable_sum_inl_iff (G := FG ⊔ SimpleGraph.edge a b)
        (H := FH) u v, hdecomp, F.2.2.2.2]
      exact reachable_sum_inl_iff u v
    · intro u v huv
      exact F.2.1 huv
    · exact F.2.2.1.of_comap ⟨Sum.inr, Sum.inr_injective⟩
    · ext u v
      have hdecomp :
          ((FG ⊔ SimpleGraph.edge a b) ⊕g FH).Reachable
              (Sum.inr u) (Sum.inr v) ↔
            (F.1 ⊔ SimpleGraph.edge (Sum.inl a) (Sum.inl b)).Reachable
              (Sum.inr u) (Sum.inr v) := by rw [hsup]
      rw [← reachable_sum_inr_iff (G := FG ⊔ SimpleGraph.edge a b)
        (H := FH) u v, hdecomp, F.2.2.2.2]
      exact reachable_sum_inr_iff u v
  invFun F := by
    refine ⟨F.1.1 ⊕g F.2.1, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      rcases x with x | x <;> rcases y with y | y
      · exact F.1.2.1 hxy
      · simp at hxy
      · simp at hxy
      · exact F.2.2.1 hxy
    · exact isAcyclic_sum F.1.2.2.1 F.2.2.2.1
    · rw [reachable_sum_inl_iff]
      exact F.1.2.2.2.1
    · have hsup := sup_edge_inl_sum_comap_eq
          (G := G) (H := H) (K := F.1.1 ⊕g F.2.1)
          (by
            intro x y hxy
            rcases x with x | x <;> rcases y with y | y
            · exact F.1.2.1 hxy
            · simp at hxy
            · simp at hxy
            · exact F.2.2.1 hxy)
          a b
      rw [← hsup]
      ext x y
      rcases x with x | x <;> rcases y with y | y
      · rw [reachable_sum_inl_iff, reachable_sum_inl_iff]
        change (F.1.1 ⊔ SimpleGraph.edge a b).Reachable x y ↔
          G.Reachable x y
        rw [F.1.2.2.2.2]
      · constructor
        · exact fun h ↦ (SimpleGraph.not_reachable_sum_inl_inr x y h).elim
        · exact fun h ↦ (SimpleGraph.not_reachable_sum_inl_inr x y h).elim
      · constructor
        · exact fun h ↦
            (SimpleGraph.not_reachable_sum_inl_inr y x h.symm).elim
        · exact fun h ↦
            (SimpleGraph.not_reachable_sum_inl_inr y x h.symm).elim
      · rw [reachable_sum_inr_iff, reachable_sum_inr_iff]
        change F.2.1.Reachable x y ↔ H.Reachable x y
        rw [F.2.2.2.2]
  left_inv F := by
    apply Subtype.ext
    exact sum_comap_eq_of_le F.2.1
  right_inv F := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl
noncomputable def relabelGraphIso
    {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    G ≃g e.simpleGraph G where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    simp
theorem relabel_reachable
    {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (u v : V) :
    (e.simpleGraph G).Reachable (e u) (e v) ↔ G.Reachable u v := by
  exact (relabelGraphIso e G).reachable_iff
theorem relabel_sup_edge
    {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) (a b : V) :
    e.simpleGraph (G ⊔ SimpleGraph.edge a b) =
      e.simpleGraph G ⊔ SimpleGraph.edge (e a) (e b) := by
  ext u v
  simp only [Equiv.simpleGraph_apply, SimpleGraph.comap_adj,
    SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq,
    Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  rw [e.symm.injective.ne_iff]
noncomputable def spanningForestEquivOfIso
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : SpanningForestType G ≃ SpanningForestType H where
  toFun F := by
    let K : SimpleGraph W := e.toEquiv.simpleGraph F.1
    refine ⟨K, ?_, ?_, ?_⟩
    · intro u v huv
      change F.1.Adj (e.symm u) (e.symm v) at huv
      simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr (F.2.1 huv)
    · exact (relabelGraphIso e.toEquiv F.1).isAcyclic_iff.mp F.2.2.1
    · ext u v
      change (e.toEquiv.simpleGraph F.1).Reachable u v ↔ H.Reachable u v
      let u' := e.symm u
      let v' := e.symm v
      have hF := relabel_reachable e.toEquiv F.1 u' v'
      have hG := e.reachable_iff (u := u') (v := v')
      have huF : e.toEquiv u' = u := e.apply_symm_apply u
      have hvF : e.toEquiv v' = v := e.apply_symm_apply v
      have huG : e u' = u := e.apply_symm_apply u
      have hvG : e v' = v := e.apply_symm_apply v
      rw [huF, hvF] at hF
      rw [huG, hvG] at hG
      have hEq : F.1.Reachable u' v' ↔ G.Reachable u' v' := by
        rw [F.2.2.2]
      exact hF.trans (hEq.trans hG.symm)
  invFun F := by
    let K : SimpleGraph V := e.symm.toEquiv.simpleGraph F.1
    refine ⟨K, ?_, ?_, ?_⟩
    · intro u v huv
      change F.1.Adj (e u) (e v) at huv
      exact e.map_rel_iff.mp (F.2.1 huv)
    · exact (relabelGraphIso e.symm.toEquiv F.1).isAcyclic_iff.mp F.2.2.1
    · ext u v
      change (e.symm.toEquiv.simpleGraph F.1).Reachable u v ↔ G.Reachable u v
      let u' := e u
      let v' := e v
      have hF := relabel_reachable e.symm.toEquiv F.1 u' v'
      have hG := e.reachable_iff (u := u) (v := v)
      have huF : e.symm.toEquiv u' = u := e.symm_apply_apply u
      have hvF : e.symm.toEquiv v' = v := e.symm_apply_apply v
      rw [huF, hvF] at hF
      have hEq : F.1.Reachable u' v' ↔ H.Reachable u' v' := by
        rw [F.2.2.2]
      exact hF.trans (hEq.trans hG)
  left_inv F := by
    apply Subtype.ext
    exact e.toEquiv.simpleGraph.symm_apply_apply F.1
  right_inv F := by
    apply Subtype.ext
    exact e.toEquiv.simpleGraph.apply_symm_apply F.1
noncomputable def abTwoForestEquivOfIso
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a b : V) :
    ABTwoForestType G a b ≃ ABTwoForestType H (e a) (e b) where
  toFun F := by
    let K : SimpleGraph W := e.toEquiv.simpleGraph F.1
    refine ⟨K, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      change F.1.Adj (e.symm u) (e.symm v) at huv
      simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr (F.2.1 huv)
    · exact (relabelGraphIso e.toEquiv F.1).isAcyclic_iff.mp F.2.2.1
    · intro hab
      have hreach := relabel_reachable e.toEquiv F.1 a b
      exact F.2.2.2.1 (hreach.mp hab)
    · change (e.toEquiv.simpleGraph F.1 ⊔
          SimpleGraph.edge (e a) (e b)).Reachable = H.Reachable
      have hsup : e.toEquiv.simpleGraph (F.1 ⊔ SimpleGraph.edge a b) =
          e.toEquiv.simpleGraph F.1 ⊔ SimpleGraph.edge (e a) (e b) := by
        simpa using relabel_sup_edge e.toEquiv F.1 a b
      rw [← hsup]
      ext u v
      let u' := e.symm u
      let v' := e.symm v
      have hF := relabel_reachable e.toEquiv
        (F.1 ⊔ SimpleGraph.edge a b) u' v'
      have hG := e.reachable_iff (u := u') (v := v')
      have huF : e.toEquiv u' = u := e.apply_symm_apply u
      have hvF : e.toEquiv v' = v := e.apply_symm_apply v
      have huG : e u' = u := e.apply_symm_apply u
      have hvG : e v' = v := e.apply_symm_apply v
      rw [huF, hvF] at hF
      rw [huG, hvG] at hG
      have hEq : (F.1 ⊔ SimpleGraph.edge a b).Reachable u' v' ↔
          G.Reachable u' v' := by
        rw [F.2.2.2.2]
      exact hF.trans (hEq.trans hG.symm)
  invFun F := by
    let K : SimpleGraph V := e.symm.toEquiv.simpleGraph F.1
    refine ⟨K, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      change F.1.Adj (e u) (e v) at huv
      exact e.map_rel_iff.mp (F.2.1 huv)
    · exact (relabelGraphIso e.symm.toEquiv F.1).isAcyclic_iff.mp F.2.2.1
    · intro hab
      change (e.symm.toEquiv.simpleGraph F.1).Reachable a b at hab
      have hreach := relabel_reachable e.symm.toEquiv F.1 (e a) (e b)
      have ha : e.symm.toEquiv (e a) = a := e.symm_apply_apply a
      have hb : e.symm.toEquiv (e b) = b := e.symm_apply_apply b
      rw [ha, hb] at hreach
      apply F.2.2.2.1
      exact hreach.mp hab
    · change (e.symm.toEquiv.simpleGraph F.1 ⊔
          SimpleGraph.edge a b).Reachable = G.Reachable
      have hsup : e.symm.toEquiv.simpleGraph
            (F.1 ⊔ SimpleGraph.edge (e a) (e b)) =
          e.symm.toEquiv.simpleGraph F.1 ⊔ SimpleGraph.edge a b := by
        have h := relabel_sup_edge e.symm.toEquiv F.1 (e a) (e b)
        have ha : e.symm.toEquiv (e a) = a := e.symm_apply_apply a
        have hb : e.symm.toEquiv (e b) = b := e.symm_apply_apply b
        rw [ha, hb] at h
        exact h
      rw [← hsup]
      ext u v
      let u' := e u
      let v' := e v
      have hF := relabel_reachable e.symm.toEquiv
        (F.1 ⊔ SimpleGraph.edge (e a) (e b)) u' v'
      have hG := e.reachable_iff (u := u) (v := v)
      have huF : e.symm.toEquiv u' = u := e.symm_apply_apply u
      have hvF : e.symm.toEquiv v' = v := e.symm_apply_apply v
      rw [huF, hvF] at hF
      have hEq : (F.1 ⊔ SimpleGraph.edge (e a) (e b)).Reachable u' v' ↔
          H.Reachable u' v' := by
        rw [F.2.2.2.2]
      exact hF.trans (hEq.trans hG)
  left_inv F := by
    apply Subtype.ext
    exact e.toEquiv.simpleGraph.symm_apply_apply F.1
  right_inv F := by
    apply Subtype.ext
    exact e.toEquiv.simpleGraph.apply_symm_apply F.1
abbrev UnreachableVertex {V : Type*} (G : SimpleGraph V) (a : V) :=
  {v : V // ¬G.Reachable a v}
def unreachableComponentGraph {V : Type*} (G : SimpleGraph V) (a : V) :
    SimpleGraph (UnreachableVertex G a) :=
  G.comap Subtype.val
noncomputable def reachablePartitionIso
    {V : Type*} (G : SimpleGraph V) (a : V) :
    reachableComponentGraph G a ⊕g unreachableComponentGraph G a ≃g G := by
  classical
  exact
    { toEquiv := Equiv.sumCompl fun v ↦ G.Reachable a v
      map_rel_iff' := by
        rintro (u | u) (v | v)
        · simp only [Equiv.sumCompl_apply_inl]
          rfl
        · simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
          constructor
          · intro huv
            exact u.2.trans huv.reachable |> v.2 |> False.elim
          · intro h
            simp at h
        · simp only [Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl]
          constructor
          · intro huv
            exact v.2.trans huv.symm.reachable |> u.2 |> False.elim
          · intro h
            simp at h
        · simp only [Equiv.sumCompl_apply_inr]
          rfl }
def InjectiveGraphHom.restrictReachableComponents
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : InjectiveGraphHom G H) (a : V) :
    InjectiveGraphHom (reachableComponentGraph G a)
      (reachableComponentGraph H (e.toEmbedding a)) where
  toEmbedding :=
    { toFun := fun v ↦
        ⟨e.toEmbedding v.1, v.2.map
          { toFun := e.toEmbedding
            map_rel' := fun hadj ↦ e.map_adj hadj }⟩
      inj' := by
        intro u v huv
        apply Subtype.ext
        exact e.toEmbedding.injective (congrArg Subtype.val huv) }
  map_adj := fun huv ↦ e.map_adj huv
theorem mem_wordsPrefixVertices_of_reachable
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ) {a v : V}
    (ha : a ∈ wordsPrefixVertices coord k)
    (hav : (wordsPrefixGraph G coord k).Reachable a v) :
    v ∈ wordsPrefixVertices coord k := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hav
  induction hav with
  | refl => exact ha
  | @tail y z _ hyz ih => exact hyz.2.2
noncomputable def reachableComponentToPrefixVertex
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ) (a : V)
    (ha : a ∈ wordsPrefixVertices coord k) :
    InjectiveGraphHom
      (reachableComponentGraph (wordsPrefixGraph G coord k) a)
      (prefixVertexGraph G coord k) where
  toEmbedding :=
    { toFun := fun v ↦
        ⟨v.1, mem_wordsPrefixVertices_of_reachable G coord k ha v.2⟩
      inj' := by
        intro u v h
        apply Subtype.ext
        exact congrArg (fun q : PrefixVertex coord k ↦ q.1) h }
  map_adj := fun huv ↦ huv
noncomputable def reachablePrefixGraphHomToHalfPlaneWindow
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2))
    (X Y : ℕ) (hX : ∀ v, (coord v).1 < X)
    (hY : ∀ v, (coord v).2 < Y)
    (a : V) (ha : a ∈ wordsPrefixVertices coord k) :
    InjectiveGraphHom
      (reachableComponentGraph (wordsPrefixGraph G coord k) a)
      (halfPlaneWindowGraph z X Y) := by
  let ep := reachableComponentToPrefixVertex G coord k a ha
  let ew := prefixGraphHomToHalfPlaneWindow G coord k hk z hLattice hcoord
    X Y hX hY
  exact
    { toEmbedding := ep.toEmbedding.trans ew.toEmbedding
      map_adj := fun huv ↦ ew.map_adj (ep.map_adj huv) }
end Dual
end SquareMaximality


