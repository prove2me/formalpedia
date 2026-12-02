-- Prove2me | Definitions.hex_f0.hex_68.Def_SquareMaximality_Dual_PlanarMinorConstruction
-- name    : SquareMaximality_Dual_PlanarMinorConstruction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T12:02:20.084263+00:00
-- url     : https://prove2.me/theorems/f0681d8d-fa4e-5788-8117-f19da29ea114
-- title:
--   Planar Minor Construction
-- statement:
--   Definitions and structural lemmas for Planar Minor Construction, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarMinorConstruction.lean

import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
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
import Theorems.hex_bf.hex_49.Thm_SquareMaximality_Dual_exists_vacancyPrimalComplementSpanningTree
import Theorems.hex_43.hex_7c.Thm_SquareMaximality_Dual_finGridEquiv_apply
import Theorems.hex_d6.hex_a1.Thm_SquareMaximality_Dual_finPoint_finGridEquiv_symm
import Theorems.hex_01.hex_d6.Thm_SquareMaximality_Dual_horizontalAbove_eq_none_iff
import Theorems.hex_58.hex_fb.Thm_SquareMaximality_Dual_horizontalBelow_eq_none_iff
import Theorems.hex_e8.hex_30.Thm_SquareMaximality_Dual_mem_canonicalBoundaryPrimal
import Theorems.hex_2b.hex_94.Thm_SquareMaximality_Dual_mem_canonicalInteriorPrimal
import Theorems.hex_3d.hex_e0.Thm_SquareMaximality_Dual_mem_encodedPrimalVacancies
import Theorems.hex_cd.hex_ec.Thm_SquareMaximality_Dual_mem_toPrimalVertices
import Theorems.hex_de.hex_9e.Thm_SquareMaximality_Dual_mem_vacancyDualEdges
import Theorems.hex_35.hex_52.Thm_SquareMaximality_Dual_mem_vacancyPrimalComplementGraph_edgeSet
import Theorems.hex_1d.hex_14.Thm_SquareMaximality_Dual_ofNatPoint_finPoint_vacancyDeletionToPrimal
import Theorems.hex_c4.hex_5c.Thm_SquareMaximality_Dual_rectangleDual_connected
import Theorems.hex_4e.hex_56.Thm_SquareMaximality_Dual_rectangleDual_horizontal_ends
import Theorems.hex_33.hex_aa.Thm_SquareMaximality_Dual_rectangleDual_not_isLoop
import Theorems.hex_78.hex_ec.Thm_SquareMaximality_Dual_rectangleDual_vertical_ends
import Theorems.hex_7e.hex_b5.Thm_SquareMaximality_Dual_vacancyDualEdges_empty
import Theorems.hex_1d.hex_03.Thm_SquareMaximality_Dual_verticalLeft_eq_none_iff
import Theorems.hex_73.hex_cc.Thm_SquareMaximality_Dual_verticalRight_eq_none_iff
import Theorems.hex_2c.hex_2d.Thm_SquareMaximality_IsRectHull_nonempty
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_87.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_card_spanningTrees
import Theorems.hex_cb.hex_c9.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_empty
import Theorems.hex_72.hex_3a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contractWithLoops_ends
import Theorems.hex_f0.hex_19.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contractWithLoops_isLoop_of_mem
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
import Theorems.hex_95.hex_c6.Thm_SquareMaximality_Multigraph_LabeledMultigraph_simpleGraphOn_mono
import Theorems.hex_c2.hex_f3.Thm_SquareMaximality_Multigraph_LabeledMultigraph_spanningForestLabel_injective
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


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
open Multigraph
open Multigraph.LabeledMultigraph
namespace Multigraph.LabeledMultigraph
variable {V E : Type*} [Fintype V] [Fintype E]
omit [Fintype E] in
/- The canonical labelled spanning forest of a connected selected subgraph
is itself a labelled spanning tree. -/
theorem spanningForestLabels_isSpanningTree_of_connected
    (G : LabeledMultigraph V E) (X : Finset E)
    (hX : (G.simpleGraphOn (X : Set E)).Connected) :
    G.IsSpanningTree (G.spanningForestLabels X) := by
  classical
  let F := G.spanningForestLabels X
  have hTconn : (G.spanningForestSubgraph X).Connected := by
    letI : Nonempty V := hX.nonempty
    refine { preconnected := ?_ }
    intro u v
    rw [G.spanningForestSubgraph_reachable_eq X]
    exact hX.preconnected u v
  have hTtree : (G.spanningForestSubgraph X).IsTree :=
    ⟨hTconn, G.spanningForestSubgraph_isAcyclic X⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e heF hloop
    obtain ⟨p, rfl⟩ := (G.mem_spanningForestLabels X e).mp heF
    apply (G.spanningForestSubgraph X).not_isDiag_of_mem_edgeSet p.2
    rw [← G.spanningForestLabel_ends X p]
    exact hloop
  · rw [G.simpleGraphOn_spanningForestLabels X]
    exact hTconn
  · letI : Fintype (G.spanningForestSubgraph X).edgeSet := Fintype.ofFinite _
    change F.card + 1 = Fintype.card V
    have hcard : F.card =
        Fintype.card (G.spanningForestSubgraph X).edgeSet := by
      dsimp only [F, LabeledMultigraph.spanningForestLabels]
      rw [Finset.card_image_of_injective]
      · simp
      · exact G.spanningForestLabel_injective X
    rw [hcard, ← SimpleGraph.edgeFinset_card]
    exact hTtree.card_edgeFinset
end Multigraph.LabeledMultigraph
namespace Dual
noncomputable section
def TreeExtensionOnlyThrough
    {V E : Type*} [Fintype V] [DecidableEq E]
    (G : LabeledMultigraph V E) (F D : Finset E) : Prop :=
  ∀ T, G.IsSpanningTree T → F ⊆ T → T ⊆ F ∪ D
theorem treeExtensionOnlyThrough_of_reachable
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : LabeledMultigraph V E)
    (hends : Function.Injective G.ends)
    (F D : Finset E)
    (hreach : ∀ e, e ∉ D → ∀ u v, G.IsLink e u v →
      (G.simpleGraphOn (F : Set E)).Reachable u v) :
    TreeExtensionOnlyThrough G F D := by
  classical
  intro T hT hFT e heT
  by_cases heF : e ∈ F
  · exact Finset.mem_union_left D heF
  by_cases heD : e ∈ D
  · exact Finset.mem_union_right F heD
  exfalso
  induction hlink : G.ends e using Sym2.inductionOn with
  | _ u v =>
      have huv : u ≠ v := by
        intro huv
        subst v
        apply hT.loopless heT
        change (G.ends e).IsDiag
        rw [hlink]
        exact Sym2.diag_isDiag _
      let K := G.simpleGraphOn (T : Set E)
      have hadjT : K.Adj u v := ⟨huv, e, heT, hlink⟩
      have hle : G.simpleGraphOn (F : Set E) ≤
          K.deleteEdges {s(u, v)} := by
        intro x y hxy
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨G.simpleGraphOn_mono hFT hxy, ?_⟩
        simp only [Set.mem_singleton_iff]
        intro hpair
        obtain ⟨_, f, hfF, hflink⟩ := hxy
        have hendsEq : G.ends f = G.ends e := by
          calc
            G.ends f = s(x, y) := hflink
            _ = s(u, v) := hpair
            _ = G.ends e := hlink.symm
        exact heF (hends hendsEq ▸ hfF)
      have hbridge : K.IsBridge s(u, v) :=
        (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
          hT.toSimpleGraph_isTree.isAcyclic) hadjT
      exact (SimpleGraph.isBridge_iff.mp hbridge)
        ((hreach e heD u v hlink).mono hle)
theorem contractedComplementEdges_isSpanningTree_of_fullComplement
    {VG VH E : Type*} [Fintype VG] [Fintype VH] [Fintype E]
    [DecidableEq E]
    (G : LabeledMultigraph VG E) (H : LabeledMultigraph VH E)
    (hHloop : ∀ e, ¬ H.IsLoop e)
    (hHconn : H.Connected)
    (hComplement : ∀ T : Finset E,
      G.IsSpanningTree T ↔
        H.IsSpanningTree (Finset.univ \ T))
    (D F : Finset E) (hFD : Disjoint F D)
    (hmax : TreeExtensionOnlyThrough G F D)
    (hconnected :
      ((H.contract D).simpleGraphOn
        (contractedComplementEdges H D F :
          Set (H.contractWithLoops D).NonLoopEdge)).Connected) :
    @LabeledMultigraph.IsSpanningTree
      (H.simpleGraphOn (D : Set E)).ConnectedComponent
      (H.contractWithLoops D).NonLoopEdge (H.contract D)
      (H.contractionComponentFintype D)
      (contractedComplementEdges H D F) := by
  classical
  letI : Fintype (H.simpleGraphOn (D : Set E)).ConnectedComponent :=
    H.contractionComponentFintype D
  letI : Fintype (H.contractWithLoops D).NonLoopEdge := Fintype.ofFinite _
  let S := contractedComplementEdges H D F
  let U := (H.contract D).spanningForestLabels S
  have hUtree : (H.contract D).IsSpanningTree U :=
    (H.contract D).spanningForestLabels_isSpanningTree_of_connected S
      hconnected
  have hUSub : U ⊆ S := (H.contract D).spanningForestLabels_subset S
  have hSU : S ⊆ U := by
    intro e heS
    by_contra heU
    let D₀ := H.spanningForestLabels D
    have hD₀forest : H.IsEdgeForest D₀ :=
      H.spanningForestLabels_isEdgeForest hHconn D
    have hD₀D : D₀ ⊆ D := H.spanningForestLabels_subset D
    have hReach :
        (H.simpleGraphOn (D₀ : Set E)).Reachable =
          (H.simpleGraphOn (D : Set E)).Reachable :=
      H.spanningForestLabels_reachable_eq D
    letI : Fintype (H.simpleGraphOn (D₀ : Set E)).ConnectedComponent :=
      H.contractionComponentFintype D₀
    letI : Fintype (H.contractWithLoops D₀).NonLoopEdge := Fintype.ofFinite _
    let φ := ContractionRelabel.contractSpanningTreeEquivOfReachableEq
      H D₀ D hReach
    let U₀ : (H.contract D₀).SpanningTree :=
      φ.symm ⟨U, hUtree⟩
    let Q₀ : {T : H.SpanningTree // D₀ ⊆ T.1} :=
      (H.contractionSpanningTreeEquiv hD₀forest).symm U₀
    let Q : H.SpanningTree := Q₀.1
    have hQval : Q.1 = H.liftContractTreeEdges D₀ U₀.1 := by
      rfl
    let P : Finset E := Finset.univ \ Q.1
    have hPtree : G.IsSpanningTree P := by
      apply (hComplement P).mpr
      simpa [P] using Q.2
    have hFP : F ⊆ P := by
      intro f hfF
      simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hfQ
      rw [hQval] at hfQ
      rcases (H.mem_liftContractTreeEdges D₀ U₀.1 f).mp hfQ with
        hfD₀ | ⟨q, hqU₀, hqf⟩
      · exact Finset.disjoint_left.mp hFD hfF (hD₀D hfD₀)
      · let q' := ContractionRelabel.contractionEdgeEquivOfReachableEq
            H D₀ D hReach q
        have hq'U : q' ∈ U := by
          have hEq : φ U₀ = (⟨U, hUtree⟩ : (H.contract D).SpanningTree) :=
            φ.apply_symm_apply ⟨U, hUtree⟩
          have hval : (φ U₀).1 = U := congrArg Subtype.val hEq
          change q' ∈ U
          rw [← hval]
          change q' ∈
            (ContractionRelabel.contractIsoOfReachableEq H D₀ D hReach).mapFinset
              U₀.1
          exact Finset.mem_map.mpr ⟨q, hqU₀, rfl⟩
        have hqval : q'.1 = f := by
          exact (ContractionRelabel.contractionEdgeEquivOfReachableEq_val
            H D₀ D hReach q).trans hqf
        have hqS : q' ∈ S := hUSub hq'U
        have hqNotF := (mem_contractedComplementEdges H D F q').mp hqS
        exact hqNotF (hqval ▸ hfF)
    have heNotD : e.1 ∉ D := by
      intro heD
      exact e.2 (H.contractWithLoops_isLoop_of_mem heD (hHloop e.1))
    have heNotF : e.1 ∉ F :=
      (mem_contractedComplementEdges H D F e).mp heS
    have heP : e.1 ∈ P := by
      simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro heQ
      rw [hQval] at heQ
      rcases (H.mem_liftContractTreeEdges D₀ U₀.1 e.1).mp heQ with
        heD₀ | ⟨q, hqU₀, hqe⟩
      · exact heNotD (hD₀D heD₀)
      · let q' := ContractionRelabel.contractionEdgeEquivOfReachableEq
            H D₀ D hReach q
        have hq'U : q' ∈ U := by
          have hEq : φ U₀ = (⟨U, hUtree⟩ : (H.contract D).SpanningTree) :=
            φ.apply_symm_apply ⟨U, hUtree⟩
          have hval : (φ U₀).1 = U := congrArg Subtype.val hEq
          change q' ∈ U
          rw [← hval]
          change q' ∈
            (ContractionRelabel.contractIsoOfReachableEq H D₀ D hReach).mapFinset
              U₀.1
          exact Finset.mem_map.mpr ⟨q, hqU₀, rfl⟩
        have hqval : q'.1 = e.1 := by
          exact (ContractionRelabel.contractionEdgeEquivOfReachableEq_val
            H D₀ D hReach q).trans hqe
        have hq'e : q' = e := Subtype.ext hqval
        exact heU (hq'e ▸ hq'U)
    have heUnion : e.1 ∈ F ∪ D := hmax P hPtree hFP heP
    exact (Finset.mem_union.mp heUnion).elim heNotF heNotD
  have hSUeq : S = U := Finset.Subset.antisymm hSU hUSub
  simpa only [S, hSUeq] using hUtree
theorem mem_of_contractWithLoops_isLoop_of_fullComplement
    {VG VH E : Type*} [Fintype VG] [Fintype VH] [Fintype E]
    [DecidableEq E]
    (G : LabeledMultigraph VG E) (H : LabeledMultigraph VH E)
    (hHconn : H.Connected)
    (hComplement : ∀ T : Finset E,
      G.IsSpanningTree T ↔
        H.IsSpanningTree (Finset.univ \ T))
    (D F : Finset E) (hFD : Disjoint F D)
    (hmax : TreeExtensionOnlyThrough G F D)
    (hTree :
      @LabeledMultigraph.IsSpanningTree
        (H.simpleGraphOn (D : Set E)).ConnectedComponent
        (H.contractWithLoops D).NonLoopEdge (H.contract D)
        (H.contractionComponentFintype D)
        (contractedComplementEdges H D F))
    {e : E} (heD : e ∉ D)
    (heLoop : (H.contractWithLoops D).IsLoop e) :
    e ∈ F := by
  classical
  let D₀ := H.spanningForestLabels D
  have hD₀forest : H.IsEdgeForest D₀ :=
    H.spanningForestLabels_isEdgeForest hHconn D
  have hD₀D : D₀ ⊆ D := H.spanningForestLabels_subset D
  have hReach :
      (H.simpleGraphOn (D₀ : Set E)).Reachable =
        (H.simpleGraphOn (D : Set E)).Reachable :=
    H.spanningForestLabels_reachable_eq D
  letI : Fintype (H.simpleGraphOn (D : Set E)).ConnectedComponent :=
    H.contractionComponentFintype D
  letI : Fintype (H.simpleGraphOn (D₀ : Set E)).ConnectedComponent :=
    H.contractionComponentFintype D₀
  letI : Fintype (H.contractWithLoops D).NonLoopEdge := Fintype.ofFinite _
  letI : Fintype (H.contractWithLoops D₀).NonLoopEdge := Fintype.ofFinite _
  let φ := ContractionRelabel.contractSpanningTreeEquivOfReachableEq
    H D₀ D hReach
  let S : (H.contract D).SpanningTree :=
    ⟨contractedComplementEdges H D F, hTree⟩
  let S₀ : (H.contract D₀).SpanningTree := φ.symm S
  let Q₀ : {T : H.SpanningTree // D₀ ⊆ T.1} :=
    (H.contractionSpanningTreeEquiv hD₀forest).symm S₀
  let Q : H.SpanningTree := Q₀.1
  have hQval : Q.1 = H.liftContractTreeEdges D₀ S₀.1 := by
    rfl
  let P : Finset E := Finset.univ \ Q.1
  have hPtree : G.IsSpanningTree P := by
    apply (hComplement P).mpr
    simpa [P] using Q.2
  have hFP : F ⊆ P := by
    intro f hfF
    simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hfQ
    rw [hQval] at hfQ
    rcases (H.mem_liftContractTreeEdges D₀ S₀.1 f).mp hfQ with
      hfD₀ | ⟨q, hqS₀, hqf⟩
    · exact Finset.disjoint_left.mp hFD hfF (hD₀D hfD₀)
    · let q' := ContractionRelabel.contractionEdgeEquivOfReachableEq
          H D₀ D hReach q
      have hq'S : q' ∈ S.1 := by
        have hEq : φ S₀ = S := φ.apply_symm_apply S
        have hval : (φ S₀).1 = S.1 := congrArg Subtype.val hEq
        rw [← hval]
        change q' ∈
          (ContractionRelabel.contractIsoOfReachableEq H D₀ D hReach).mapFinset
            S₀.1
        exact Finset.mem_map.mpr ⟨q, hqS₀, rfl⟩
      have hqval : q'.1 = f :=
        (ContractionRelabel.contractionEdgeEquivOfReachableEq_val
          H D₀ D hReach q).trans hqf
      have hqNotF :=
        (mem_contractedComplementEdges H D F q').mp hq'S
      exact hqNotF (hqval ▸ hfF)
  have heP : e ∈ P := by
    simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro heQ
    rw [hQval] at heQ
    rcases (H.mem_liftContractTreeEdges D₀ S₀.1 e).mp heQ with
      heD₀ | ⟨q, hqS₀, hqe⟩
    · exact heD (hD₀D heD₀)
    · let q' := ContractionRelabel.contractionEdgeEquivOfReachableEq
          H D₀ D hReach q
      have hqval : q'.1 = e :=
        (ContractionRelabel.contractionEdgeEquivOfReachableEq_val
          H D₀ D hReach q).trans hqe
      exact q'.2 (hqval ▸ heLoop)
  rcases Finset.mem_union.mp (hmax P hPtree hFP heP) with heF | heD'
  · exact heF
  · exact False.elim (heD heD')
noncomputable def vacancyPrimalTreeLabels
    {R S : ℕ} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (T : SimpleSpanningTreeType (inducedGrid D)) :
    Finset (RectangleEdge (R + 1) (S + 1)) :=
  labelsOfSimpleSubgraph (rectanglePrimal (R + 1) (S + 1))
    (T.1.map (vacancyDeletionToPrimal hD))
theorem simpleGraphOn_vacancyPrimalTreeLabels
    {R S : ℕ} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (T : SimpleSpanningTreeType (inducedGrid D)) :
    (rectanglePrimal (R + 1) (S + 1)).simpleGraphOn
        (vacancyPrimalTreeLabels hD T :
          Set (RectangleEdge (R + 1) (S + 1))) =
      T.1.map (vacancyDeletionToPrimal hD) := by
  apply simpleGraphOn_labelsOfSimpleSubgraph
  intro u v huv
  rw [SimpleGraph.map_adj] at huv
  rcases huv with ⟨p, q, hpq, rfl, rfl⟩
  exact (vacancyDeletionPrimalGraphEmbedding hD).toHom.map_adj
    (T.2.1 hpq)
theorem vacancyPrimalTreeLabels_isAcyclic
    {R S : ℕ} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (T : SimpleSpanningTreeType (inducedGrid D)) :
    ((rectanglePrimal (R + 1) (S + 1)).simpleGraphOn
      (vacancyPrimalTreeLabels hD T :
        Set (RectangleEdge (R + 1) (S + 1)))).IsAcyclic := by
  rw [simpleGraphOn_vacancyPrimalTreeLabels]
  exact SimpleGraph.IsAcyclic.map_embedding T.2.2.isAcyclic
    (vacancyDeletionToPrimal hD)
theorem vacancyDeletionToPrimal_not_mem
    {R S : ℕ} {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (p : {p : Point // p ∈ D}) :
    vacancyDeletionToPrimal hD p ∉ X := by
  intro hpX
  have hpNotD := (hdelete (vacancyDeletionToPrimal hD p)).mp hpX
  apply hpNotD
  rw [ofNatPoint_finPoint_vacancyDeletionToPrimal]
  exact p.2
theorem vacancyPrimalTreeLabels_disjoint_vacancyDualEdges
    {R S : ℕ} {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : SimpleSpanningTreeType (inducedGrid D)) :
    Disjoint (vacancyPrimalTreeLabels hD T) (vacancyDualEdges X) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e heT heD
  have heEdge := (mem_labelsOfSimpleSubgraph
    (rectanglePrimal (R + 1) (S + 1))
    (T.1.map (vacancyDeletionToPrimal hD)) e).mp heT
  induction hends : (rectanglePrimal (R + 1) (S + 1)).ends e using
      Sym2.inductionOn with
  | _ u v =>
      have huvMap : (T.1.map (vacancyDeletionToPrimal hD)).Adj u v := by
        rw [← SimpleGraph.mem_edgeSet, ← hends]
        exact heEdge
      rw [SimpleGraph.map_adj] at huvMap
      rcases huvMap with ⟨p, q, hpq, rfl, rfl⟩
      rw [mem_vacancyDualEdges] at heD
      rcases heD with ⟨x, hxX, hxe⟩
      have hxEnds := (primalIncident_iff_mem_rectanglePrimal_ends x e).mp hxe
      rw [hends, Sym2.mem_iff] at hxEnds
      rcases hxEnds with hx | hx
      · subst x
        exact vacancyDeletionToPrimal_not_mem hD hdelete p hxX
      · subst x
        exact vacancyDeletionToPrimal_not_mem hD hdelete q hxX
theorem vacancyPrimalTreeLabels_reachable_of_not_mem
    {R S : ℕ} {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : SimpleSpanningTreeType (inducedGrid D))
    (e : RectangleEdge (R + 1) (S + 1))
    (heD : e ∉ vacancyDualEdges X)
    (u v : Fin (R + 1) × Fin (S + 1))
    (hlink : (rectanglePrimal (R + 1) (S + 1)).IsLink e u v) :
    ((rectanglePrimal (R + 1) (S + 1)).simpleGraphOn
      (vacancyPrimalTreeLabels hD T :
        Set (RectangleEdge (R + 1) (S + 1)))).Reachable u v := by
  have huX : u ∉ X := by
    intro hu
    apply heD
    apply mem_vacancyDualEdges.mpr
    refine ⟨u, hu, ?_⟩
    apply (primalIncident_iff_mem_rectanglePrimal_ends u e).mpr
    rw [hlink]
    exact Sym2.mem_mk_left u v
  have hvX : v ∉ X := by
    intro hv
    apply heD
    apply mem_vacancyDualEdges.mpr
    refine ⟨v, hv, ?_⟩
    apply (primalIncident_iff_mem_rectanglePrimal_ends v e).mpr
    rw [hlink]
    exact Sym2.mem_mk_right u v
  let pu := vacancyRemainingToDeletion hD hdelete u huX
  let pv := vacancyRemainingToDeletion hD hdelete v hvX
  have hpupv : T.1.Reachable pu pv := T.2.2.connected.preconnected pu pv
  have hmapped : (T.1.map (vacancyDeletionToPrimal hD)).Reachable
      (vacancyDeletionToPrimal hD pu)
      (vacancyDeletionToPrimal hD pv) :=
    hpupv.map (SimpleGraph.Embedding.map
      (vacancyDeletionToPrimal hD) T.1).toHom
  rw [vacancyDeletionToPrimal_remainingToDeletion,
    vacancyDeletionToPrimal_remainingToDeletion] at hmapped
  rw [simpleGraphOn_vacancyPrimalTreeLabels]
  exact hmapped
noncomputable def vacancyContractedCotree
    {R S : ℕ} {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (T : SimpleSpanningTreeType (inducedGrid D)) :
    Finset ((rectangleDual (R + 1) (S + 1)).contractWithLoops
      (vacancyDualEdges X)).NonLoopEdge :=
  contractedComplementEdges (rectangleDual (R + 1) (S + 1))
    (vacancyDualEdges X) (vacancyPrimalTreeLabels hD T)
@[simp] theorem mem_vacancyContractedCotree
    {R S : ℕ} {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (T : SimpleSpanningTreeType (inducedGrid D))
    (e : ((rectangleDual (R + 1) (S + 1)).contractWithLoops
      (vacancyDualEdges X)).NonLoopEdge) :
    e ∈ vacancyContractedCotree hD T ↔
      e.1 ∉ vacancyPrimalTreeLabels hD T := by
  exact mem_contractedComplementEdges _ _ _ _
theorem vacancyContractedCotree_isSpanningTree
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : SimpleSpanningTreeType (inducedGrid D)) :
    @LabeledMultigraph.IsSpanningTree
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (vacancyDualEdges X :
          Set (RectangleEdge (R + 1) (S + 1)))).ConnectedComponent
      ((rectangleDual (R + 1) (S + 1)).contractWithLoops
        (vacancyDualEdges X)).NonLoopEdge
      ((rectangleDual (R + 1) (S + 1)).contract (vacancyDualEdges X))
      ((rectangleDual (R + 1) (S + 1)).contractionComponentFintype
        (vacancyDualEdges X))
      (vacancyContractedCotree hD T) := by
  let G := rectanglePrimal (R + 1) (S + 1)
  let H := rectangleDual (R + 1) (S + 1)
  let C := vacancyDualEdges X
  let F := vacancyPrimalTreeLabels hD T
  apply contractedComplementEdges_isSpanningTree_of_fullComplement
    G H
  · intro e
    exact rectangleDual_not_isLoop (by omega) (by omega) e
  · exact rectangleDual_connected (by omega) (by omega)
  · exact canonicalRectangleTreeComplementLaw hR hS
  · exact vacancyPrimalTreeLabels_disjoint_vacancyDualEdges
      hD hdelete T
  · apply treeExtensionOnlyThrough_of_reachable G
      (rectanglePrimal_ends_injective (R + 1) (S + 1))
    intro e heC u v huv
    exact vacancyPrimalTreeLabels_reachable_of_not_mem
      hD hdelete T e heC u v huv
  · exact contractedComplementEdges_connected_of_cutBoundaryEven
      G H rectanglePrimal_not_isLoop
      (rectanglePrimal_ends_injective (R + 1) (S + 1))
      (rectangleDual_connected (by omega) (by omega))
      (rectanglePrimal_dualCutBoundaryEven hR hS)
      C F (vacancyPrimalTreeLabels_isAcyclic hD T)
noncomputable def vacancyDeletionCotreeMap
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : SimpleSpanningTreeType (inducedGrid D)) :
    ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree := by
  let H := rectangleDual (R + 1) (S + 1)
  let C := vacancyDualEdges X
  let raw : @LabeledMultigraph.SpanningTree
      (H.simpleGraphOn (C : Set (RectangleEdge (R + 1) (S + 1)))).ConnectedComponent
      (H.contractWithLoops C).NonLoopEdge (H.contract C)
      (H.contractionComponentFintype C) inferInstance :=
    ⟨vacancyContractedCotree hD T,
      vacancyContractedCotree_isSpanningTree hR hS hD hdelete T⟩
  exact spanningTreeEquivOfFintype (H.contract C)
    (H.contractionComponentFintype C) inferInstance raw
@[simp] theorem vacancyDeletionCotreeMap_val
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : SimpleSpanningTreeType (inducedGrid D)) :
    (vacancyDeletionCotreeMap hR hS hD hdelete T).1 =
      vacancyContractedCotree hD T := by
  rfl
noncomputable def vacancyPrimalComplementSpanningTree
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (hconn : (inducedGrid D).Connected)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree) :
    SimpleSpanningTreeType (inducedGrid D) :=
  Classical.choose
    (exists_vacancyPrimalComplementSpanningTree
      hR hS hD hdelete hconn T)
theorem vacancyPrimalComplementSpanningTree_le
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (hconn : (inducedGrid D).Connected)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree) :
    (vacancyPrimalComplementSpanningTree
      hR hS hD hdelete hconn T).1 ≤
      vacancyPrimalComplementGraph hR hS hD hdelete T :=
  Classical.choose_spec
    (exists_vacancyPrimalComplementSpanningTree
      hR hS hD hdelete hconn T)
theorem not_mem_vacancyPrimalTreeLabels_of_le_complement
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree)
    (U : SimpleSpanningTreeType (inducedGrid D))
    (hU : U.1 ≤ vacancyPrimalComplementGraph hR hS hD hdelete T)
    (e : ((rectangleDual (R + 1) (S + 1)).contractWithLoops
      (vacancyDualEdges X)).NonLoopEdge)
    (heT : e ∈ T.1) :
    e.1 ∉ vacancyPrimalTreeLabels hD U := by
  intro heU
  have heMapped := (mem_labelsOfSimpleSubgraph
    (rectanglePrimal (R + 1) (S + 1))
    (U.1.map (vacancyDeletionToPrimal hD)) e.1).mp heU
  let p := vacancyContractedEdgeToDeletionEmbedding
    hR hS hD hdelete e
  have hmap : Sym2.map (vacancyDeletionToPrimal hD) p.1 =
      (rectanglePrimal (R + 1) (S + 1)).ends e.1 := by
    exact map_vacancyAvailableEdgeToDeletion hD hdelete
      ⟨e.1, vacancyContractedNonLoopEdge_not_mem hR hS X e⟩
  have hpU : p.1 ∈ U.1.edgeSet := by
    apply (SimpleGraph.Embedding.map
      (vacancyDeletionToPrimal hD) U.1).map_mem_edgeSet_iff.mp
    change Sym2.map (vacancyDeletionToPrimal hD) p.1 ∈
      (U.1.map (vacancyDeletionToPrimal hD)).edgeSet
    rw [hmap]
    exact heMapped
  have hpComp : p.1 ∈
      (vacancyPrimalComplementGraph hR hS hD hdelete T).edgeSet := by
    induction hp : p.1 using Sym2.inductionOn with
    | _ u v =>
        rw [hp] at hpU
        rw [SimpleGraph.mem_edgeSet] at hpU ⊢
        exact hU hpU
  have hpNotTree :=
    (mem_vacancyPrimalComplementGraph_edgeSet
      hR hS hD hdelete T p).mp hpComp
  apply hpNotTree
  rw [vacancyContractedTreeDeletionEdges, Finset.mem_map]
  exact ⟨e, heT, rfl⟩
theorem vacancyDeletionCotreeMap_primalComplementSpanningTree
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (hconn : (inducedGrid D).Connected)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree) :
    vacancyDeletionCotreeMap hR hS hD hdelete
        (vacancyPrimalComplementSpanningTree
          hR hS hD hdelete hconn T) = T := by
  let U := vacancyPrimalComplementSpanningTree
    hR hS hD hdelete hconn T
  have hsub : T.1 ⊆
      (vacancyDeletionCotreeMap hR hS hD hdelete U).1 := by
    intro e heT
    rw [vacancyDeletionCotreeMap_val,
      mem_vacancyContractedCotree]
    exact not_mem_vacancyPrimalTreeLabels_of_le_complement
      hR hS hD hdelete T U
      (vacancyPrimalComplementSpanningTree_le
        hR hS hD hdelete hconn T) e heT
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  have hTcard := T.2.card_edges_add_one
  have hUcard := (vacancyDeletionCotreeMap
    hR hS hD hdelete U).2.card_edges_add_one
  omega
theorem vacancyPrimalTreeLabels_subset_of_cotreeMap_eq
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T U : SimpleSpanningTreeType (inducedGrid D))
    (hTU : vacancyDeletionCotreeMap hR hS hD hdelete T =
      vacancyDeletionCotreeMap hR hS hD hdelete U) :
    vacancyPrimalTreeLabels hD T ⊆ vacancyPrimalTreeLabels hD U := by
  intro e heT
  let G := rectanglePrimal (R + 1) (S + 1)
  let H := rectangleDual (R + 1) (S + 1)
  let C := vacancyDualEdges X
  have heNotC : e ∉ C := by
    exact fun heC => Finset.disjoint_left.mp
      (vacancyPrimalTreeLabels_disjoint_vacancyDualEdges
        hD hdelete T) heT heC
  by_cases heLoop : (H.contractWithLoops C).IsLoop e
  · apply mem_of_contractWithLoops_isLoop_of_fullComplement
      G H (rectangleDual_connected (by omega) (by omega))
      (canonicalRectangleTreeComplementLaw hR hS)
      C (vacancyPrimalTreeLabels hD U)
      (vacancyPrimalTreeLabels_disjoint_vacancyDualEdges
        hD hdelete U)
    · apply treeExtensionOnlyThrough_of_reachable G
        (rectanglePrimal_ends_injective (R + 1) (S + 1))
      intro f hfC u v huv
      exact vacancyPrimalTreeLabels_reachable_of_not_mem
        hD hdelete U f hfC u v huv
    · exact vacancyContractedCotree_isSpanningTree
        hR hS hD hdelete U
    · exact heNotC
    · exact heLoop
  · let q : (H.contractWithLoops C).NonLoopEdge := ⟨e, heLoop⟩
    have hqNotT : q ∉ vacancyContractedCotree hD T := by
      intro hqT
      exact (mem_vacancyContractedCotree hD T q).mp hqT heT
    by_contra heU
    have hqU : q ∈ vacancyContractedCotree hD U :=
      (mem_vacancyContractedCotree hD U q).mpr heU
    have hval := congrArg Subtype.val hTU
    rw [vacancyDeletionCotreeMap_val,
      vacancyDeletionCotreeMap_val] at hval
    exact hqNotT (hval.symm ▸ hqU)
theorem vacancyDeletionCotreeMap_injective
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D) :
    Function.Injective
      (vacancyDeletionCotreeMap hR hS hD hdelete) := by
  intro T U hTU
  have hlabels : vacancyPrimalTreeLabels hD T =
      vacancyPrimalTreeLabels hD U :=
    Finset.Subset.antisymm
      (vacancyPrimalTreeLabels_subset_of_cotreeMap_eq
        hR hS hD hdelete T U hTU)
      (vacancyPrimalTreeLabels_subset_of_cotreeMap_eq
        hR hS hD hdelete U T hTU.symm)
  apply Subtype.ext
  apply SimpleGraph.map_injective (vacancyDeletionToPrimal hD)
  rw [← simpleGraphOn_vacancyPrimalTreeLabels hD T,
    ← simpleGraphOn_vacancyPrimalTreeLabels hD U, hlabels]
noncomputable def vacancyDeletionTreeEquivOfCoordinateData
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))}
    {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (hconn : (inducedGrid D).Connected) :
    VacancyDeletionTreeEquiv R S X D :=
  Equiv.ofBijective
    (vacancyDeletionCotreeMap hR hS hD hdelete)
    ⟨vacancyDeletionCotreeMap_injective hR hS hD hdelete, by
      intro T
      refine ⟨vacancyPrimalComplementSpanningTree
        hR hS hD hdelete hconn T, ?_⟩
      exact vacancyDeletionCotreeMap_primalComplementSpanningTree
        hR hS hD hdelete hconn T⟩
end
end Dual
end SquareMaximality


