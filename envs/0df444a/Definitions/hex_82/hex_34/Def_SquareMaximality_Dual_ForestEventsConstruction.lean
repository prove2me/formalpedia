-- Prove2me | Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
-- name    : SquareMaximality_Dual_ForestEventsConstruction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:58:07.876765+00:00
-- url     : https://prove2.me/theorems/82349e3e-4157-5605-b238-0060829f1cf3
-- title:
--   Forest Events Construction
-- statement:
--   Definitions and structural lemmas for Forest Events Construction, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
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
import Theorems.hex_ff.hex_4a.Thm_SquareMaximality_Dual_finPoint_injective
import Theorems.hex_01.hex_d6.Thm_SquareMaximality_Dual_horizontalAbove_eq_none_iff
import Theorems.hex_58.hex_fb.Thm_SquareMaximality_Dual_horizontalBelow_eq_none_iff
import Theorems.hex_fc.hex_92.Thm_SquareMaximality_Dual_kingSeparated_boundary_interior
import Theorems.hex_7f.hex_a7.Thm_SquareMaximality_Dual_kingSeparated_interior
import Theorems.hex_e8.hex_30.Thm_SquareMaximality_Dual_mem_canonicalBoundaryPrimal
import Theorems.hex_2b.hex_94.Thm_SquareMaximality_Dual_mem_canonicalInteriorPrimal
import Theorems.hex_3d.hex_e0.Thm_SquareMaximality_Dual_mem_encodedPrimalVacancies
import Theorems.hex_cd.hex_ec.Thm_SquareMaximality_Dual_mem_toPrimalVertices
import Theorems.hex_de.hex_9e.Thm_SquareMaximality_Dual_mem_vacancyDualEdges
import Theorems.hex_4e.hex_56.Thm_SquareMaximality_Dual_rectangleDual_horizontal_ends
import Theorems.hex_78.hex_ec.Thm_SquareMaximality_Dual_rectangleDual_vertical_ends
import Theorems.hex_9e.hex_d8.Thm_SquareMaximality_Dual_unionEdgeBlocks_canonicalDualEdgeBlock
import Theorems.hex_7e.hex_b5.Thm_SquareMaximality_Dual_vacancyDualEdges_empty
import Theorems.hex_1d.hex_03.Thm_SquareMaximality_Dual_verticalLeft_eq_none_iff
import Theorems.hex_73.hex_cc.Thm_SquareMaximality_Dual_verticalRight_eq_none_iff
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_87.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_card_spanningTrees
import Theorems.hex_cb.hex_c9.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_empty
import Theorems.hex_3f.hex_79.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_eq_spanningTreeCount_contract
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
import Theorems.hex_18.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_isEdgeForest_mono
import Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
import Theorems.hex_60.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_diagonal
import Theorems.hex_22.hex_c1.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mapVertices_ends
import Theorems.hex_64.hex_11.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mapVertices_isLink
import Theorems.hex_0d.hex_38.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mem_unionEdgeBlocks
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_95.hex_c6.Thm_SquareMaximality_Multigraph_LabeledMultigraph_simpleGraphOn_mono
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
namespace Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
namespace ContractionRelabel
variable {V E : Type*} [Fintype V] [Fintype E]
structure Iso (G : LabeledMultigraph V E)
    {W D : Type*} [Fintype W] [Fintype D]
    (H : LabeledMultigraph W D) where
  vertexEquiv : V ≃ W
  edgeEquiv : E ≃ D
  map_ends : ∀ e, H.ends (edgeEquiv e) = Sym2.map vertexEquiv (G.ends e)
namespace Iso
variable {G : LabeledMultigraph V E}
variable {W D : Type*} [Fintype W] [Fintype D]
variable {H : LabeledMultigraph W D}
def mapFinset (e : Iso G H) (F : Finset E) : Finset D :=
  F.map e.edgeEquiv.toEmbedding
omit [Fintype V] [Fintype E] in
@[simp] theorem mem_mapFinset (e : Iso G H) (F : Finset E) (d : D) :
    d ∈ e.mapFinset F ↔ e.edgeEquiv.symm d ∈ F := by
  classical
  simp [mapFinset]
omit [Fintype V] [Fintype E] in
@[simp] theorem mapFinset_card (e : Iso G H) (F : Finset E) :
    (e.mapFinset F).card = F.card := by
  classical
  exact Finset.card_map _
def simpleGraphOnIso (e : Iso G H) (F : Finset E) :
    G.simpleGraphOn (F : Set E) ≃g
      H.simpleGraphOn (e.mapFinset F : Set D) where
  toEquiv := e.vertexEquiv
  map_rel_iff' := by
    intro u v
    constructor
    · rintro ⟨huv, d, hdF, hdlink⟩
      let a := e.edgeEquiv.symm d
      have haF : a ∈ F := (e.mem_mapFinset F d).mp hdF
      have hda : e.edgeEquiv a = d := e.edgeEquiv.apply_symm_apply d
      refine ⟨fun h => huv (congrArg e.vertexEquiv h), a, haF, ?_⟩
      change G.ends a = s(u, v)
      apply Sym2.map.injective e.vertexEquiv.injective
      rw [Sym2.map_mk, ← e.map_ends a, hda, hdlink]
    · rintro ⟨huv, a, haF, halink⟩
      refine ⟨e.vertexEquiv.injective.ne huv,
        e.edgeEquiv a, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨a, haF, rfl⟩
      · change H.ends (e.edgeEquiv a) =
          s(e.vertexEquiv u, e.vertexEquiv v)
        rw [e.map_ends a, halink, Sym2.map_mk]
omit [Fintype E] in
/-- Relabelling preserves the labelled spanning-tree predicate. -/
theorem isSpanningTree_mapFinset_iff (e : Iso G H) (F : Finset E) :
    H.IsSpanningTree (e.mapFinset F) ↔ G.IsSpanningTree F := by
  constructor
  · intro h
    refine ⟨?_, (e.simpleGraphOnIso F).connected_iff.mpr h.selected_connected, ?_⟩
    · intro a haF haLoop
      have hmapMem : e.edgeEquiv a ∈ e.mapFinset F :=
        Finset.mem_map.mpr ⟨a, haF, rfl⟩
      apply h.loopless hmapMem
      change (H.ends (e.edgeEquiv a)).IsDiag
      rw [e.map_ends a]
      exact haLoop.map
    · have hc := h.card_edges_add_one
      rw [e.mapFinset_card F] at hc
      rw [Fintype.card_congr e.vertexEquiv]
      exact hc
  · intro h
    refine ⟨?_, (e.simpleGraphOnIso F).connected_iff.mp h.selected_connected, ?_⟩
    · intro d hdF hdLoop
      let a := e.edgeEquiv.symm d
      have haF : a ∈ F := (e.mem_mapFinset F d).mp hdF
      apply h.loopless haF
      apply (Sym2.isDiag_map e.vertexEquiv.injective).mp
      change (Sym2.map e.vertexEquiv (G.ends a)).IsDiag
      rw [← e.map_ends a, e.edgeEquiv.apply_symm_apply]
      exact hdLoop
    · rw [e.mapFinset_card F, h.card_edges_add_one]
      exact Fintype.card_congr e.vertexEquiv
def symm (e : Iso G H) : Iso H G where
  vertexEquiv := e.vertexEquiv.symm
  edgeEquiv := e.edgeEquiv.symm
  map_ends := by
    intro d
    calc
      G.ends (e.edgeEquiv.symm d) =
          Sym2.map e.vertexEquiv.symm
            (Sym2.map e.vertexEquiv (G.ends (e.edgeEquiv.symm d))) := by
        rw [Sym2.map_map]
        simp
      _ = Sym2.map e.vertexEquiv.symm (H.ends d) := by
        rw [← e.map_ends (e.edgeEquiv.symm d)]
        simp
def mapSpanningTree (e : Iso G H) (T : G.SpanningTree) : H.SpanningTree :=
  ⟨e.mapFinset T.1, (e.isSpanningTree_mapFinset_iff T.1).mpr T.2⟩
def spanningTreeEquiv (e : Iso G H) : G.SpanningTree ≃ H.SpanningTree where
  toFun := e.mapSpanningTree
  invFun := e.symm.mapSpanningTree
  left_inv T := by
    apply Subtype.ext
    ext a
    simp [mapSpanningTree, mapFinset, symm]
  right_inv T := by
    apply Subtype.ext
    ext d
    simp [mapSpanningTree, mapFinset, symm]
end Iso
def componentEquivOfReachableEq
    (K L : SimpleGraph V) (hReach : K.Reachable = L.Reachable) :
    K.ConnectedComponent ≃ L.ConnectedComponent where
  toFun := SimpleGraph.ConnectedComponent.lift
    (fun v => L.connectedComponentMk v) (by
      intro u v p hp
      apply SimpleGraph.ConnectedComponent.sound
      rw [← hReach]
      exact p.reachable)
  invFun := SimpleGraph.ConnectedComponent.lift
    (fun v => K.connectedComponentMk v) (by
      intro u v p hp
      apply SimpleGraph.ConnectedComponent.sound
      rw [hReach]
      exact p.reachable)
  left_inv c := c.ind (fun _ => rfl)
  right_inv c := c.ind (fun _ => rfl)
omit [Fintype V] in
@[simp] theorem componentEquivOfReachableEq_mk
    (K L : SimpleGraph V) (hReach : K.Reachable = L.Reachable) (v : V) :
    componentEquivOfReachableEq K L hReach (K.connectedComponentMk v) =
      L.connectedComponentMk v :=
  rfl
variable (G : LabeledMultigraph V E)
omit [Fintype V] [Fintype E] in
/-- An original label collapses after contraction precisely according to the
reachability relation generated by the contracted labels. -/
theorem contractWithLoops_isLoop_iff_reachable
    (F : Finset E) (e : E) :
    (G.contractWithLoops F).IsLoop e ↔
      ∃ u v, G.IsLink e u v ∧
        (G.simpleGraphOn (F : Set E)).Reachable u v := by
  induction hends : G.ends e using Sym2.inductionOn with
  | _ u v =>
      constructor
      · intro h
        refine ⟨u, v, hends, ?_⟩
        change (Sym2.map (G.contractionMap F) (G.ends e)).IsDiag at h
        rw [hends, Sym2.map_mk, Sym2.mk_isDiag_iff] at h
        exact SimpleGraph.ConnectedComponent.exact h
      · rintro ⟨a, b, hab, hreach⟩
        have hpairs : s(a, b) = s(u, v) := hab.symm.trans hends
        have hcomp : G.contractionMap F a = G.contractionMap F b :=
          SimpleGraph.ConnectedComponent.sound hreach
        change (Sym2.map (G.contractionMap F) (G.ends e)).IsDiag
        rw [hends, ← hpairs, Sym2.map_mk, hcomp]
        exact Sym2.diag_isDiag _
omit [Fintype V] [Fintype E] in
/-- If two contracted label sets generate the same reachability relation,
an original label survives one contraction exactly when it survives the
other. -/
theorem contractWithLoops_isLoop_iff_of_reachable_eq
    (F X : Finset E)
    (hReach : (G.simpleGraphOn (F : Set E)).Reachable =
      (G.simpleGraphOn (X : Set E)).Reachable)
    (e : E) :
    (G.contractWithLoops F).IsLoop e ↔
      (G.contractWithLoops X).IsLoop e := by
  rw [contractWithLoops_isLoop_iff_reachable G F e,
    contractWithLoops_isLoop_iff_reachable G X e]
  simp only [hReach]
def contractionEdgeEquivOfReachableEq
    (F X : Finset E)
    (hReach : (G.simpleGraphOn (F : Set E)).Reachable =
      (G.simpleGraphOn (X : Set E)).Reachable) :
    (G.contractWithLoops F).NonLoopEdge ≃
      (G.contractWithLoops X).NonLoopEdge where
  toFun e := ⟨e.1, fun h => e.2
    ((contractWithLoops_isLoop_iff_of_reachable_eq G F X hReach e.1).mpr h)⟩
  invFun e := ⟨e.1, fun h => e.2
    ((contractWithLoops_isLoop_iff_of_reachable_eq G F X hReach e.1).mp h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
omit [Fintype V] [Fintype E] in
@[simp] theorem contractionEdgeEquivOfReachableEq_val
    (F X : Finset E)
    (hReach : (G.simpleGraphOn (F : Set E)).Reachable =
      (G.simpleGraphOn (X : Set E)).Reachable)
    (e : (G.contractWithLoops F).NonLoopEdge) :
    (contractionEdgeEquivOfReachableEq G F X hReach e).1 = e.1 :=
  rfl
noncomputable local instance contractionNonLoopEdgeFintype (F : Finset E) :
    Fintype (G.contractWithLoops F).NonLoopEdge :=
  Fintype.ofFinite _
def contractIsoOfReachableEq
    (F X : Finset E)
    (hReach : (G.simpleGraphOn (F : Set E)).Reachable =
      (G.simpleGraphOn (X : Set E)).Reachable) :
    Iso (G.contract F) (G.contract X) where
  vertexEquiv := componentEquivOfReachableEq
    (G.simpleGraphOn (F : Set E)) (G.simpleGraphOn (X : Set E)) hReach
  edgeEquiv := contractionEdgeEquivOfReachableEq G F X hReach
  map_ends := by
    intro e
    change Sym2.map (G.contractionMap X) (G.ends e.1) =
      Sym2.map
        (componentEquivOfReachableEq
          (G.simpleGraphOn (F : Set E))
          (G.simpleGraphOn (X : Set E)) hReach)
        (Sym2.map (G.contractionMap F) (G.ends e.1))
    induction hends : G.ends e.1 using Sym2.inductionOn with
    | _ u v =>
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.map_mk]
        rfl
def contractSpanningTreeEquivOfReachableEq
    (F X : Finset E)
    (hReach : (G.simpleGraphOn (F : Set E)).Reachable =
      (G.simpleGraphOn (X : Set E)).Reachable) :
    (G.contract F).SpanningTree ≃ (G.contract X).SpanningTree :=
  (contractIsoOfReachableEq G F X hReach).spanningTreeEquiv
end ContractionRelabel
end
end Dual
namespace Multigraph.LabeledMultigraph
variable {V E : Type*} [Fintype V] [Fintype E]
variable (G : LabeledMultigraph V E)
noncomputable def spanningForestSubgraph (X : Finset E) : SimpleGraph V :=
  Classical.choose
    (G.simpleGraphOn (X : Set E)).exists_isAcyclic_reachable_eq_le
omit [Fintype V] [Fintype E] in
theorem spanningForestSubgraph_le (X : Finset E) :
    G.spanningForestSubgraph X ≤ G.simpleGraphOn (X : Set E) :=
  (Classical.choose_spec
    (G.simpleGraphOn (X : Set E)).exists_isAcyclic_reachable_eq_le).1
omit [Fintype V] [Fintype E] in
theorem spanningForestSubgraph_isAcyclic (X : Finset E) :
    (G.spanningForestSubgraph X).IsAcyclic :=
  (Classical.choose_spec
    (G.simpleGraphOn (X : Set E)).exists_isAcyclic_reachable_eq_le).2.1
omit [Fintype V] [Fintype E] in
theorem spanningForestSubgraph_reachable_eq (X : Finset E) :
    (G.spanningForestSubgraph X).Reachable =
      (G.simpleGraphOn (X : Set E)).Reachable :=
  (Classical.choose_spec
    (G.simpleGraphOn (X : Set E)).exists_isAcyclic_reachable_eq_le).2.2
omit [Fintype V] [Fintype E] in
theorem exists_spanningForestLabel (X : Finset E)
    (p : (G.spanningForestSubgraph X).edgeSet) :
    ∃ e ∈ X, G.ends e = p.1 := by
  induction hp : p.1 using Sym2.inductionOn with
  | _ u v =>
      have huv : (G.spanningForestSubgraph X).Adj u v := by
        rw [← SimpleGraph.mem_edgeSet, ← hp]
        exact p.2
      rcases G.spanningForestSubgraph_le X huv with
        ⟨_huv, e, heX, hlink⟩
      exact ⟨e, heX, hlink⟩
noncomputable def spanningForestLabel (X : Finset E)
    (p : (G.spanningForestSubgraph X).edgeSet) : E :=
  Classical.choose (G.exists_spanningForestLabel X p)
omit [Fintype V] [Fintype E] in
@[simp] theorem spanningForestLabel_mem (X : Finset E)
    (p : (G.spanningForestSubgraph X).edgeSet) :
    G.spanningForestLabel X p ∈ X :=
  (Classical.choose_spec (G.exists_spanningForestLabel X p)).1
omit [Fintype V] [Fintype E] in
@[simp] theorem spanningForestLabel_ends (X : Finset E)
    (p : (G.spanningForestSubgraph X).edgeSet) :
    G.ends (G.spanningForestLabel X p) = p.1 :=
  (Classical.choose_spec (G.exists_spanningForestLabel X p)).2
noncomputable def spanningForestLabels (X : Finset E) : Finset E := by
  classical
  letI := Fintype.ofFinite (G.spanningForestSubgraph X).edgeSet
  exact Finset.univ.image (G.spanningForestLabel X)
omit [Fintype E] in
@[simp] theorem mem_spanningForestLabels (X : Finset E) (e : E) :
    e ∈ G.spanningForestLabels X ↔
      ∃ p : (G.spanningForestSubgraph X).edgeSet,
        G.spanningForestLabel X p = e := by
  classical
  simp [spanningForestLabels]
omit [Fintype E] in
theorem spanningForestLabels_subset (X : Finset E) :
    G.spanningForestLabels X ⊆ X := by
  intro e he
  obtain ⟨p, rfl⟩ := (G.mem_spanningForestLabels X e).mp he
  exact G.spanningForestLabel_mem X p
omit [Fintype E] in
/-- The labelled forest recovers the chosen simple spanning forest exactly. -/
theorem simpleGraphOn_spanningForestLabels (X : Finset E) :
    G.simpleGraphOn (G.spanningForestLabels X : Set E) =
      G.spanningForestSubgraph X := by
  ext u v
  constructor
  · rintro ⟨huv, e, he, hlink⟩
    obtain ⟨p, rfl⟩ := (G.mem_spanningForestLabels X e).mp he
    have hpEnds := G.spanningForestLabel_ends X p
    have hpPair : p.1 = s(u, v) := hpEnds.symm.trans hlink
    rw [← SimpleGraph.mem_edgeSet, ← hpPair]
    exact p.2
  · intro huv
    let p : (G.spanningForestSubgraph X).edgeSet := ⟨s(u, v), huv⟩
    refine ⟨huv.ne, G.spanningForestLabel X p, ?_, ?_⟩
    · exact (G.mem_spanningForestLabels X _).mpr ⟨p, rfl⟩
    · exact G.spanningForestLabel_ends X p
omit [Fintype E] in
/-- The selected labels generate exactly the same contraction components as
the full label set `X`. -/
theorem spanningForestLabels_reachable_eq (X : Finset E) :
    (G.simpleGraphOn (G.spanningForestLabels X : Set E)).Reachable =
      (G.simpleGraphOn (X : Set E)).Reachable := by
  rw [G.simpleGraphOn_spanningForestLabels X]
  exact G.spanningForestSubgraph_reachable_eq X
omit [Fintype V] [Fintype E] in
theorem exists_extensionLabel
    {U : SimpleGraph V} (hUG : U ≤ G.toSimpleGraph)
    (p : U.edgeSet) : ∃ e, G.ends e = p.1 := by
  induction hp : p.1 using Sym2.inductionOn with
  | _ u v =>
      have huv : U.Adj u v := by
        rw [← SimpleGraph.mem_edgeSet, ← hp]
        exact p.2
      rcases hUG huv with ⟨_huv, e, hlink⟩
      exact ⟨e, hlink⟩
theorem spanningForestLabels_isEdgeForest
    (hG : G.Connected) (X : Finset E) :
    G.IsEdgeForest (G.spanningForestLabels X) := by
  classical
  let T := G.spanningForestSubgraph X
  have hTG : T ≤ G.toSimpleGraph := by
    rw [← G.simpleGraphOn_univ]
    exact (G.spanningForestSubgraph_le X).trans
      (G.simpleGraphOn_mono (Set.subset_univ _))
  obtain ⟨U, hTU, hUG, hUtree⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic hTG
      (G.spanningForestSubgraph_isAcyclic X)
  let extensionLabel : U.edgeSet → E := fun p =>
    if hp : p.1 ∈ T.edgeSet then
      G.spanningForestLabel X ⟨p.1, hp⟩
    else Classical.choose (G.exists_extensionLabel hUG p)
  have extensionLabel_ends (p : U.edgeSet) :
      G.ends (extensionLabel p) = p.1 := by
    dsimp only [extensionLabel]
    split
    · exact G.spanningForestLabel_ends X _
    · exact Classical.choose_spec (G.exists_extensionLabel hUG p)
  have extensionLabel_injective : Function.Injective extensionLabel := by
    intro p q hpq
    apply Subtype.ext
    rw [← extensionLabel_ends p, ← extensionLabel_ends q, hpq]
  let treeLabels : Finset E := by
    letI := Fintype.ofFinite U.edgeSet
    exact Finset.univ.image extensionLabel
  have mem_treeLabels (e : E) :
      e ∈ treeLabels ↔ ∃ p : U.edgeSet, extensionLabel p = e := by
    letI := Fintype.ofFinite U.edgeSet
    simp [treeLabels]
  have simpleGraphOn_treeLabels :
      G.simpleGraphOn (treeLabels : Set E) = U := by
    ext u v
    constructor
    · rintro ⟨huv, e, he, hlink⟩
      obtain ⟨p, rfl⟩ := (mem_treeLabels e).mp he
      have hpPair : p.1 = s(u, v) :=
        (extensionLabel_ends p).symm.trans hlink
      rw [← SimpleGraph.mem_edgeSet, ← hpPair]
      exact p.2
    · intro huv
      let p : U.edgeSet := ⟨s(u, v), huv⟩
      refine ⟨huv.ne, extensionLabel p, ?_, extensionLabel_ends p⟩
      exact (mem_treeLabels _).mpr ⟨p, rfl⟩
  have treeLabels_isSpanningTree : G.IsSpanningTree treeLabels := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he hloop
      obtain ⟨p, rfl⟩ := (mem_treeLabels e).mp he
      apply U.not_isDiag_of_mem_edgeSet p.2
      rw [← extensionLabel_ends p]
      exact hloop
    · rw [simpleGraphOn_treeLabels]
      exact hUtree.connected
    · letI := Fintype.ofFinite U.edgeSet
      have hcard : treeLabels.card = Fintype.card U.edgeSet := by
        dsimp only [treeLabels]
        rw [Finset.card_image_of_injective]
        · simp
        · exact extensionLabel_injective
      rw [hcard]
      rw [← SimpleGraph.edgeFinset_card]
      exact hUtree.card_edgeFinset
  refine ⟨⟨treeLabels, treeLabels_isSpanningTree⟩, ?_⟩
  intro e he
  obtain ⟨p, rfl⟩ := (G.mem_spanningForestLabels X e).mp he
  have hpU : p.1 ∈ U.edgeSet := by
    induction hp : p.1 using Sym2.inductionOn with
    | _ u v =>
        rw [SimpleGraph.mem_edgeSet]
        apply hTU
        rw [← SimpleGraph.mem_edgeSet, ← hp]
        exact p.2
  let q : U.edgeSet := ⟨p.1, hpU⟩
  apply (mem_treeLabels _).mpr
  refine ⟨q, ?_⟩
  simp [extensionLabel, q, T, p.2]
noncomputable def restrictSpanningForestWalkToBlock
    {ι : Type*} [Fintype ι]
    (B : ι → Finset E)
    (hSupport : Pairwise fun i j ↦
      Disjoint
        (G.simpleGraphOn (B i : Set E)).support
        (G.simpleGraphOn (B j : Set E)).support)
    (i : ι) {u v : V}
    (p : (G.simpleGraphOn
      (G.spanningForestLabels (unionEdgeBlocks B) : Set E)).Walk u v)
    (hu : u ∈ (G.simpleGraphOn (B i : Set E)).support) :
    (G.simpleGraphOn
      (G.spanningForestLabels (unionEdgeBlocks B) ∩ B i : Set E)).Walk u v := by
  classical
  induction p with
  | nil => exact .nil
  | @cons u v w huv p ih =>
      have hstep :
          (G.simpleGraphOn
            (G.spanningForestLabels (unionEdgeBlocks B) ∩ B i :
              Set E)).Adj u v ∧
          v ∈ (G.simpleGraphOn (B i : Set E)).support := by
        rcases huv with ⟨huvne, e, heForest, hends⟩
        have heUnion : e ∈ unionEdgeBlocks B :=
          G.spanningForestLabels_subset (unionEdgeBlocks B) heForest
        rcases mem_unionEdgeBlocks.mp heUnion with ⟨j, hej⟩
        have huvj : (G.simpleGraphOn (B j : Set E)).Adj u v :=
          ⟨huvne, e, hej, hends⟩
        have huj : u ∈ (G.simpleGraphOn (B j : Set E)).support :=
          (SimpleGraph.mem_support _).mpr ⟨v, huvj⟩
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hSupport hne) huj hu
        subst j
        exact ⟨⟨huvne, e, ⟨heForest, hej⟩, hends⟩,
          (SimpleGraph.mem_support _).mpr ⟨u, huvj.symm⟩⟩
      exact .cons hstep.1 (ih hstep.2)
omit [Fintype E] in
/-- Restricting the chosen labelled spanning forest of a union of
vertex-disjoint blocks to one block preserves that block's reachability
relation. -/
theorem spanningForestLabels_inter_reachable_eq
    {ι : Type*} [Fintype ι]
    (B : ι → Finset E)
    (hSupport : Pairwise fun i j ↦
      Disjoint
        (G.simpleGraphOn (B i : Set E)).support
        (G.simpleGraphOn (B j : Set E)).support)
    (i : ι) :
    (G.simpleGraphOn
      (G.spanningForestLabels (unionEdgeBlocks B) ∩ B i : Set E)).Reachable =
    (G.simpleGraphOn (B i : Set E)).Reachable := by
  classical
  apply funext
  intro u
  apply funext
  intro v
  apply propext
  constructor
  · intro huv
    exact huv.mono (G.simpleGraphOn_mono Set.inter_subset_right)
  · intro huv
    by_cases huvEq : u = v
    · subst v
      rfl
    · have hu : u ∈ (G.simpleGraphOn (B i : Set E)).support :=
        (SimpleGraph.mem_support _).mpr
          (huv.nonempty_neighborSet_left huvEq)
      have hBlockUnion : B i ⊆ unionEdgeBlocks B := by
        intro e he
        exact mem_unionEdgeBlocks.mpr ⟨i, he⟩
      have huvUnion : (G.simpleGraphOn
          (unionEdgeBlocks B : Set E)).Reachable u v :=
        huv.mono (G.simpleGraphOn_mono hBlockUnion)
      have huvForest : (G.simpleGraphOn
          (G.spanningForestLabels (unionEdgeBlocks B) : Set E)).Reachable u v := by
        rw [G.spanningForestLabels_reachable_eq]
        exact huvUnion
      rcases huvForest with ⟨p⟩
      exact ⟨G.restrictSpanningForestWalkToBlock B hSupport i p hu⟩
end Multigraph.LabeledMultigraph
namespace Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
abbrev VacancyDeletionTreeEquiv
    (R S : ℕ) (X : Finset (Fin (R + 1) × Fin (S + 1)))
    (D : Finset Point) :=
  SimpleSpanningTreeType (inducedGrid D) ≃
    ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree
structure CanonicalVacancyDeletionTreeEquivs
    (A : Finset Point) (R S : ℕ) : Type where
  whole : VacancyDeletionTreeEquiv R S
    (encodedPrimalVacancies R S A) A
  boundary : VacancyDeletionTreeEquiv R S
    (canonicalBoundaryPrimal R S A)
    (rectangle 0 0 (R + 1) (S + 1) \
      Boundary.canonicalBoundary R S A)
  interior : ∀ i, VacancyDeletionTreeEquiv R S
    (canonicalInteriorPrimal R S A i)
    (rectangle 0 0 (R + 1) (S + 1) \
      Boundary.canonicalInterior R S A i)
theorem rectangleDual_spanningTreeCount_eq_tauRect_of_complementLaw
    (R S : ℕ)
    (hRectangle : RectangleTreeComplementLaw (R + 1) (S + 1)) :
    (rectangleDual (R + 1) (S + 1)).spanningTreeCount =
      tauRect (R + 1) (S + 1) := by
  unfold LabeledMultigraph.spanningTreeCount tauRect tau treeCount
  exact Nat.card_congr
    (rectangleTreeEquivOfComplementLaw R S hRectangle).symm
theorem containmentCount_eq_tau_of_vacancyDeletionTreeEquiv
    (R S : ℕ) (X : Finset (Fin (R + 1) × Fin (S + 1)))
    (D : Finset Point)
    (F : Finset (RectangleEdge (R + 1) (S + 1)))
    (hF : (rectangleDual (R + 1) (S + 1)).IsEdgeForest F)
    (hReach :
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (F : Set (RectangleEdge (R + 1) (S + 1)))).Reachable =
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (vacancyDualEdges X : Set (RectangleEdge (R + 1) (S + 1)))).Reachable)
    (hDeletion : VacancyDeletionTreeEquiv R S X D) :
    (rectangleDual (R + 1) (S + 1)).containmentCount F = tau D := by
  let G := rectangleDual (R + 1) (S + 1)
  calc
    G.containmentCount F = (G.contract F).spanningTreeCount :=
      G.containmentCount_eq_spanningTreeCount_contract hF
    _ = (G.contract (vacancyDualEdges X)).spanningTreeCount := by
      unfold LabeledMultigraph.spanningTreeCount
      exact Nat.card_congr
        (ContractionRelabel.contractSpanningTreeEquivOfReachableEq
          G F (vacancyDualEdges X) hReach)
    _ = tau D := by
      unfold LabeledMultigraph.spanningTreeCount tau treeCount
      exact Nat.card_congr hDeletion.symm
theorem containmentRatio_eq_tau_div_tauRect_of_complementLaws
    (R S : ℕ) (X : Finset (Fin (R + 1) × Fin (S + 1)))
    (D : Finset Point)
    (F : Finset (RectangleEdge (R + 1) (S + 1)))
    (hF : (rectangleDual (R + 1) (S + 1)).IsEdgeForest F)
    (hReach :
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (F : Set (RectangleEdge (R + 1) (S + 1)))).Reachable =
      ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (vacancyDualEdges X : Set (RectangleEdge (R + 1) (S + 1)))).Reachable)
    (hRectangle : RectangleTreeComplementLaw (R + 1) (S + 1))
    (hDeletion : VacancyDeletionTreeEquiv R S X D) :
    (rectangleDual (R + 1) (S + 1)).containmentRatio F =
      (tau D : ℝ) / (tauRect (R + 1) (S + 1) : ℝ) := by
  unfold LabeledMultigraph.containmentRatio
  rw [containmentCount_eq_tau_of_vacancyDeletionTreeEquiv
      R S X D F hF hReach hDeletion,
    rectangleDual_spanningTreeCount_eq_tauRect_of_complementLaw
      R S hRectangle]
noncomputable def canonicalGlobalVacancyForest
    (R S : ℕ) (A : Finset Point) :
    Finset (RectangleEdge (R + 1) (S + 1)) :=
  (rectangleDual (R + 1) (S + 1)).spanningForestLabels
    (vacancyDualEdges (encodedPrimalVacancies R S A))
noncomputable def canonicalGlobalVacancyForestBlock
    (R S : ℕ) (A : Finset Point)
    (i : Option (Fin (Boundary.canonicalInteriorCount R S A))) :
    Finset (RectangleEdge (R + 1) (S + 1)) :=
  canonicalGlobalVacancyForest R S A ∩ canonicalDualEdgeBlock R S A i
theorem canonicalGlobalVacancyForestBlock_subset
    (R S : ℕ) (A : Finset Point)
    (i : Option (Fin (Boundary.canonicalInteriorCount R S A))) :
    canonicalGlobalVacancyForestBlock R S A i ⊆
      canonicalDualEdgeBlock R S A i :=
  Finset.inter_subset_right
theorem unionEdgeBlocks_canonicalGlobalVacancyForestBlock
    (R S : ℕ) (A : Finset Point) :
    LabeledMultigraph.unionEdgeBlocks
      (canonicalGlobalVacancyForestBlock R S A) =
        canonicalGlobalVacancyForest R S A := by
  classical
  ext e
  rw [LabeledMultigraph.mem_unionEdgeBlocks]
  constructor
  · rintro ⟨i, hi⟩
    exact (Finset.mem_inter.mp hi).1
  · intro he
    have heFull : e ∈ vacancyDualEdges (encodedPrimalVacancies R S A) :=
      (rectangleDual (R + 1) (S + 1)).spanningForestLabels_subset _ he
    rw [← unionEdgeBlocks_canonicalDualEdgeBlock R S A,
      LabeledMultigraph.mem_unionEdgeBlocks] at heFull
    rcases heFull with ⟨i, hi⟩
    exact ⟨i, Finset.mem_inter.mpr ⟨he, hi⟩⟩
def CanonicalGlobalForestRestrictionLaw
    (R S : ℕ) (A : Finset Point) : Prop :=
  ∀ i : Option (Fin (Boundary.canonicalInteriorCount R S A)),
    ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
      (canonicalGlobalVacancyForestBlock R S A i :
        Set (RectangleEdge (R + 1) (S + 1)))).Reachable =
    ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
      (canonicalDualEdgeBlock R S A i :
        Set (RectangleEdge (R + 1) (S + 1)))).Reachable
noncomputable def canonicalForestEventsOfDeletionComplementLawsAndRestriction
    (R S : ℕ) (A : Finset Point)
    (hRectangle : RectangleTreeComplementLaw (R + 1) (S + 1))
    (hRestriction : CanonicalGlobalForestRestrictionLaw R S A)
    (hWhole : VacancyDeletionTreeEquiv R S
      (encodedPrimalVacancies R S A) A)
    (hBoundary : VacancyDeletionTreeEquiv R S
      (canonicalBoundaryPrimal R S A)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalBoundary R S A))
    (hInterior : ∀ i, VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i)) :
    CanonicalForestEvents A R S := by
  let G := rectangleDual (R + 1) (S + 1)
  have hGconn : G.Connected := rectangleDual_connected_pos (by omega) (by omega)
  have hGlobalForest : G.IsEdgeForest
      (canonicalGlobalVacancyForest R S A) :=
    G.spanningForestLabels_isEdgeForest hGconn _
  have hBlockForest (i) : G.IsEdgeForest
      (canonicalGlobalVacancyForestBlock R S A i) :=
    G.isEdgeForest_mono hGlobalForest Finset.inter_subset_left
  refine {
    block := canonicalGlobalVacancyForestBlock R S A
    block_subset := canonicalGlobalVacancyForestBlock_subset R S A
    unionForest := ?_
    ambientPositive := LabeledMultigraph.spanningTreeCount_pos_of_connected
      G hGconn
    wholeEvent := ?_
    boundaryEvent := ?_
    interiorEvent := ?_
  }
  · rw [unionEdgeBlocks_canonicalGlobalVacancyForestBlock]
    exact hGlobalForest
  · rw [unionEdgeBlocks_canonicalGlobalVacancyForestBlock]
    exact containmentRatio_eq_tau_div_tauRect_of_complementLaws
      R S (encodedPrimalVacancies R S A) A
      (canonicalGlobalVacancyForest R S A) hGlobalForest
      (G.spanningForestLabels_reachable_eq _) hRectangle hWhole
  · exact containmentRatio_eq_tau_div_tauRect_of_complementLaws
      R S (canonicalBoundaryPrimal R S A)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalBoundary R S A)
      (canonicalGlobalVacancyForestBlock R S A none)
      (hBlockForest none) (hRestriction none) hRectangle hBoundary
  · intro i
    exact containmentRatio_eq_tau_div_tauRect_of_complementLaws
      R S (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i)
      (canonicalGlobalVacancyForestBlock R S A (some i))
      (hBlockForest (some i)) (hRestriction (some i)) hRectangle
      (hInterior i)
theorem isPerimeter_of_primalIncident_of_none_mem_rectangleDual_ends
    {R S : ℕ} (p : Fin (R + 1) × Fin (S + 1))
    (e : RectangleEdge (R + 1) (S + 1))
    (hp : PrimalIncident p e)
    (heNone : none ∈ (rectangleDual (R + 1) (S + 1)).ends e) :
    Boundary.IsPerimeter R S (finPoint p) := by
  cases e with
  | horizontal e =>
      change p = horizontalPrimalLeft e ∨
        p = horizontalPrimalRight e at hp
      change none ∈ s(horizontalBelow e, horizontalAbove e) at heNone
      rcases Sym2.mem_iff.mp heNone with hbelow | habove
      · have hy : e.y.1 = 0 :=
          (horizontalBelow_eq_none_iff e).mp hbelow.symm
        rcases hp with rfl | rfl <;>
          simp [Boundary.IsPerimeter, finPoint, horizontalPrimalLeft,
            horizontalPrimalRight, hy]
      · have hy : ¬e.y.1 + 1 < S + 1 :=
          (horizontalAbove_eq_none_iff e).mp habove.symm
        rcases hp with rfl | rfl <;>
          simp only [Boundary.IsPerimeter, finPoint, horizontalPrimalLeft,
            horizontalPrimalRight]
        all_goals right; right; right; omega
  | vertical e =>
      change p = verticalPrimalBottom e ∨ p = verticalPrimalTop e at hp
      change none ∈ s(verticalLeft e, verticalRight e) at heNone
      rcases Sym2.mem_iff.mp heNone with hleft | hright
      · have hx : e.x.1 = 0 :=
          (verticalLeft_eq_none_iff e).mp hleft.symm
        rcases hp with rfl | rfl <;>
          simp [Boundary.IsPerimeter, finPoint, verticalPrimalBottom,
            verticalPrimalTop, hx]
      · have hx : ¬e.x.1 + 1 < R + 1 :=
          (verticalRight_eq_none_iff e).mp hright.symm
        rcases hp with rfl | rfl <;>
          simp only [Boundary.IsPerimeter, finPoint, verticalPrimalBottom,
            verticalPrimalTop]
        all_goals right; left; omega
theorem dualEdgeGraph_not_adj_none_of_not_perimeter
    {R S : ℕ} {X : Finset (Fin (R + 1) × Fin (S + 1))}
    (hX : ∀ p ∈ X, ¬Boundary.IsPerimeter R S (finPoint p))
    (v : RectangleDualVertex (R + 1) (S + 1)) :
    ¬(dualEdgeGraph X).Adj none v := by
  rintro ⟨_hne, e, heX, hlink⟩
  rcases mem_vacancyDualEdges.mp heX with ⟨p, hpX, hpinc⟩
  apply hX p hpX
  apply isPerimeter_of_primalIncident_of_none_mem_rectangleDual_ends p e hpinc
  rw [hlink]
  exact Sym2.mem_mk_left _ _
theorem kingAdjacent_of_ne_of_mem_same_faceCorners
    {R S : ℕ} (p q : Fin (R + 1) × Fin (S + 1))
    (f : BoundedFace (R + 1) (S + 1))
    (hpq : p ≠ q)
    (hp : finPoint p ∈ Boundary.faceCorners (f.1.1, f.2.1))
    (hq : finPoint q ∈ Boundary.faceCorners (f.1.1, f.2.1)) :
    Boundary.KingAdjacent (finPoint p) (finPoint q) := by
  rw [Boundary.mem_faceCorners] at hp hq
  simp only [finPoint] at hp hq
  refine ⟨finPoint_injective.ne hpq, ?_, ?_⟩
  · simp only [finPoint]
    simp [Nat.dist]
    omega
  · simp only [finPoint]
    simp [Nat.dist]
    omega
theorem exists_selected_corner_of_mem_dualEdgeGraph_support_some
    {R S : ℕ} {X : Finset (Fin (R + 1) × Fin (S + 1))}
    (f : BoundedFace (R + 1) (S + 1))
    (hf : some f ∈ (dualEdgeGraph X).support) :
    ∃ p ∈ X, finPoint p ∈ Boundary.faceCorners (f.1.1, f.2.1) := by
  rw [SimpleGraph.mem_support] at hf
  rcases hf with ⟨v, hfv⟩
  rw [dualEdgeGraph_adj_iff] at hfv
  rcases hfv with ⟨_hne, e, heX, hlink⟩
  have heIncident : some f ∈
      (rectangleDual (R + 1) (S + 1)).ends e := by
    rw [hlink]
    exact Sym2.mem_mk_left _ _
  rcases faceSideEdge_surjective_incident f ⟨e, heIncident⟩ with ⟨d, hd⟩
  rcases mem_vacancyDualEdges.mp heX with ⟨p, hpX, hpe⟩
  refine ⟨p, hpX,
    finPoint_mem_faceCorners_of_primalIncident_faceSideEdge f d p ?_⟩
  exact hd.symm ▸ hpe
theorem disjoint_dualEdgeGraph_support_of_kingSeparated_of_not_perimeter
    {R S : ℕ}
    {X Y : Finset (Fin (R + 1) × Fin (S + 1))}
    (hsep : ∀ p ∈ X, ∀ q ∈ Y,
      p ≠ q ∧ ¬Boundary.KingAdjacent (finPoint p) (finPoint q))
    (hY : ∀ q ∈ Y, ¬Boundary.IsPerimeter R S (finPoint q)) :
    Disjoint (dualEdgeGraph X).support (dualEdgeGraph Y).support := by
  rw [Set.disjoint_left]
  intro v hvX hvY
  cases v with
  | none =>
      rw [SimpleGraph.mem_support] at hvY
      rcases hvY with ⟨w, hyw⟩
      exact dualEdgeGraph_not_adj_none_of_not_perimeter hY w hyw
  | some f =>
      rcases exists_selected_corner_of_mem_dualEdgeGraph_support_some f hvX with
        ⟨p, hpX, hpf⟩
      rcases exists_selected_corner_of_mem_dualEdgeGraph_support_some f hvY with
        ⟨q, hqY, hqf⟩
      have hpq := hsep p hpX q hqY
      exact hpq.2
        (kingAdjacent_of_ne_of_mem_same_faceCorners p q f hpq.1 hpf hqf)
theorem canonicalDualEdgeBlock_support_pairwiseDisjoint
    (R S : ℕ) (A : Finset Point) :
    Pairwise fun i j ↦
      Disjoint
        ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
          (canonicalDualEdgeBlock R S A i :
            Set (RectangleEdge (R + 1) (S + 1)))).support
        ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
          (canonicalDualEdgeBlock R S A j :
            Set (RectangleEdge (R + 1) (S + 1)))).support := by
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j =>
          simpa [canonicalDualEdgeBlock, dualEdgeGraph] using
            (disjoint_dualEdgeGraph_support_of_kingSeparated_of_not_perimeter
              (kingSeparated_boundary_interior R S A j)
              (fun _ hp => canonicalInteriorPrimal_not_perimeter hp))
  | some i =>
      cases j with
      | none =>
          simpa [canonicalDualEdgeBlock, dualEdgeGraph] using
            (disjoint_dualEdgeGraph_support_of_kingSeparated_of_not_perimeter
              (kingSeparated_boundary_interior R S A i)
              (fun _ hp => canonicalInteriorPrimal_not_perimeter hp)).symm
      | some j =>
          have hij' : i ≠ j := by
            intro h
            exact hij (congrArg some h)
          simpa [canonicalDualEdgeBlock, dualEdgeGraph] using
            (disjoint_dualEdgeGraph_support_of_kingSeparated_of_not_perimeter
              (kingSeparated_interior R S A hij')
              (fun _ hp => canonicalInteriorPrimal_not_perimeter hp))
theorem canonicalGlobalForestRestrictionLaw
    (R S : ℕ) (A : Finset Point) :
    CanonicalGlobalForestRestrictionLaw R S A := by
  intro i
  let G := rectangleDual (R + 1) (S + 1)
  have h := G.spanningForestLabels_inter_reachable_eq
    (canonicalDualEdgeBlock R S A)
    (canonicalDualEdgeBlock_support_pairwiseDisjoint R S A) i
  rw [unionEdgeBlocks_canonicalDualEdgeBlock R S A] at h
  simpa [G, canonicalGlobalVacancyForestBlock,
    canonicalGlobalVacancyForest] using h
noncomputable def canonicalForestEventsOfDeletionComplementLaws
    (R S : ℕ) (A : Finset Point)
    (hRectangle : RectangleTreeComplementLaw (R + 1) (S + 1))
    (hWhole : VacancyDeletionTreeEquiv R S
      (encodedPrimalVacancies R S A) A)
    (hBoundary : VacancyDeletionTreeEquiv R S
      (canonicalBoundaryPrimal R S A)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalBoundary R S A))
    (hInterior : ∀ i, VacancyDeletionTreeEquiv R S
      (canonicalInteriorPrimal R S A i)
      (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i)) :
    CanonicalForestEvents A R S :=
  canonicalForestEventsOfDeletionComplementLawsAndRestriction
    R S A hRectangle (canonicalGlobalForestRestrictionLaw R S A)
    hWhole hBoundary hInterior
noncomputable def CanonicalVacancyDeletionTreeEquivs.canonicalForestEvents
    {A : Finset Point} {R S : ℕ}
    (d : CanonicalVacancyDeletionTreeEquivs A R S)
    (hR : 1 ≤ R) (hS : 1 ≤ S) :
    CanonicalForestEvents A R S :=
  canonicalForestEventsOfDeletionComplementLaws R S A
    (canonicalRectangleTreeComplementLaw hR hS)
    d.whole d.boundary d.interior
end
end Dual
end SquareMaximality


