-- Prove2me | solution 1 for SquareMaximality.Dual.wordsPrefixGraph_succ_eq_seriesExtension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:24:04.503959+00:00
-- url     : https://prove2.me/submissions/deca825f-a510-453b-abeb-5900a0d4a32a

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Theorems.hex_55.hex_6d.Thm_SquareMaximality_Dual_unitSquareSWVertex_coord
import Theorems.hex_e4.hex_a9.Thm_SquareMaximality_Dual_unitSquareNECornerVertex_coord
import Theorems.hex_e3.hex_6a.Thm_SquareMaximality_Dual_unitSquareSW_SE_adj
import Theorems.hex_00.hex_42.Thm_SquareMaximality_Dual_unitSquareSE_NE_adj
import Theorems.hex_86.hex_28.Thm_SquareMaximality_Dual_mem_wordsPrefixVertices_of_key_lt
import Theorems.hex_98.hex_69.Thm_SquareMaximality_Dual_key_lt_of_mem_wordsPrefixVertices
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
import Theorems.hex_4c.hex_82.Thm_SquareMaximality_Dual_unitSquareSEVertex_coord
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


section
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open scoped BigOperators
private theorem wordsPrefixVertices_succ
    {V : Type*} [Fintype V] [DecidableEq V]
    (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) :
    wordsPrefixVertices coord (k + 1) =
      insert ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩)
        (wordsPrefixVertices coord k) := by
  classical
  ext w
  simp only [wordsPrefixVertices, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert]
  constructor
  · intro hw
    by_cases hwk :
        ((wordsOnPageOrderIso coord).toEquiv.symm w).1 < k
    · exact Or.inr hwk
    · left
      have hval : ((wordsOnPageOrderIso coord).toEquiv.symm w).1 = k := by
        omega
      have hfin : (wordsOnPageOrderIso coord).toEquiv.symm w = ⟨k, hk⟩ :=
        Fin.ext hval
      calc
        w = (wordsOnPageOrderIso coord).toEquiv
            ((wordsOnPageOrderIso coord).toEquiv.symm w) :=
          ((wordsOnPageOrderIso coord).toEquiv.apply_symm_apply w).symm
        _ = (wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩ :=
          congrArg (wordsOnPageOrderIso coord).toEquiv hfin
  · rintro (rfl | hw)
    · rw [(wordsOnPageOrderIso coord).toEquiv.symm_apply_apply]
      change k < k + 1
      omega
    · omega
private theorem unitSquareSW_mem_wordsPrefix
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    unitSquareSWVertex hsquare ∈ wordsPrefixVertices coord k := by
  apply mem_wordsPrefixVertices_of_key_lt coord k hk
  rw [unitSquareSWVertex_coord, hcoord]
  simp only [wordsOnPageKey, Prod.Lex.lt_iff, ofLex_toLex]
  exact Or.inr ⟨trivial, by omega⟩
private theorem unitSquareNE_mem_wordsPrefix
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    unitSquareNECornerVertex hsquare ∈ wordsPrefixVertices coord k := by
  apply mem_wordsPrefixVertices_of_key_lt coord k hk
  rw [unitSquareNECornerVertex_coord, hcoord]
  simp only [wordsOnPageKey, Prod.Lex.lt_iff, ofLex_toLex]
  exact Or.inl (by omega)
private theorem earlier_lattice_neighbor_of_southeast
    (z w : Boundary.LatticePoint)
    (hadj : Boundary.faceLattice.Adj (z.1 + 1, z.2) w)
    (hkey : wordsOnPageKey w < wordsOnPageKey (z.1 + 1, z.2)) :
    w = z ∨ w = (z.1 + 1, z.2 + 1) := by
  rcases w with ⟨wx, wy⟩
  have hstep := (Boundary.faceLattice_adj_iff_step
    (z.1 + 1, z.2) (wx, wy)).mp hadj
  simp only [Boundary.latticePointToPoint,
    ClosedWalk.Step.vector_east, ClosedWalk.Step.vector_west,
    ClosedWalk.Step.vector_north, ClosedWalk.Step.vector_south,
    Prod.mk_sub_mk, Prod.mk.injEq] at hstep
  norm_num [Nat.cast_add] at hstep
  simp only [wordsOnPageKey, Prod.Lex.lt_iff, ofLex_toLex] at hkey
  rcases hstep with hstep | hstep | hstep | hstep
  · right
    apply Prod.ext <;> omega
  · left
    apply Prod.ext <;> omega
  · right
    apply Prod.ext <;> omega
  · left
    apply Prod.ext <;> omega
end Dual
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hLattice : G ≤ Boundary.faceLattice.comap coord)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    wordsPrefixGraph G coord (k + 1) =
      seriesExtension (wordsPrefixGraph G coord k)
        ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩)
        (unitSquareSWVertex hsquare)
        (unitSquareNECornerVertex hsquare) := by
  classical
  let v := (wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩
  let sw := unitSquareSWVertex hsquare
  let ne := unitSquareNECornerVertex hsquare
  have hsucc := wordsPrefixVertices_succ coord k hk
  have hswOld : sw ∈ wordsPrefixVertices coord k :=
    unitSquareSW_mem_wordsPrefix coord k hk z hsquare hcoord
  have hneOld : ne ∈ wordsPrefixVertices coord k :=
    unitSquareNE_mem_wordsPrefix coord k hk z hsquare hcoord
  have hvse : v = unitSquareSEVertex hsquare := by
    apply coord.injective
    rw [unitSquareSEVertex_coord]
    exact hcoord
  have hGvsw : G.Adj v sw := by
    rw [hvse]
    exact (unitSquareSW_SE_adj hsquare).symm
  have hGvne : G.Adj v ne := by
    rw [hvse]
    exact unitSquareSE_NE_adj hsquare
  ext x y
  change (G.Adj x y ∧ x ∈ wordsPrefixVertices coord (k + 1) ∧
      y ∈ wordsPrefixVertices coord (k + 1)) ↔
    ((G.Adj x y ∧ x ∈ wordsPrefixVertices coord k ∧
        y ∈ wordsPrefixVertices coord k) ∨
      (SimpleGraph.edge v sw).Adj x y) ∨
      (SimpleGraph.edge v ne).Adj x y
  constructor
  · rintro ⟨hGxy, hx, hy⟩
    rw [hsucc] at hx hy
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | hxOld <;> rcases hy with rfl | hyOld
    · exact (G.loopless.irrefl _ hGxy).elim
    · have hlat : Boundary.faceLattice.Adj (z.1 + 1, z.2) (coord y) := by
        rw [← hcoord]
        exact hLattice hGxy
      have hkey := key_lt_of_mem_wordsPrefixVertices coord k hk y hyOld
      rw [hcoord] at hkey
      rcases earlier_lattice_neighbor_of_southeast z (coord y) hlat hkey with
        hySW | hyNE
      · have hyEq : y = sw := by
          apply coord.injective
          exact hySW.trans (unitSquareSWVertex_coord hsquare).symm
        subst y
        left
        right
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hGvsw.ne⟩
      · have hyEq : y = ne := by
          apply coord.injective
          exact hyNE.trans (unitSquareNECornerVertex_coord hsquare).symm
        subst y
        right
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inl ⟨rfl, rfl⟩, hGvne.ne⟩
    · have hlat : Boundary.faceLattice.Adj (z.1 + 1, z.2) (coord x) := by
        rw [← hcoord]
        exact hLattice hGxy.symm
      have hkey := key_lt_of_mem_wordsPrefixVertices coord k hk x hxOld
      rw [hcoord] at hkey
      rcases earlier_lattice_neighbor_of_southeast z (coord x) hlat hkey with
        hxSW | hxNE
      · have hxEq : x = sw := by
          apply coord.injective
          exact hxSW.trans (unitSquareSWVertex_coord hsquare).symm
        subst x
        left
        right
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inr ⟨rfl, rfl⟩, hGvsw.ne.symm⟩
      · have hxEq : x = ne := by
          apply coord.injective
          exact hxNE.trans (unitSquareNECornerVertex_coord hsquare).symm
        subst x
        right
        rw [SimpleGraph.edge_adj]
        exact ⟨Or.inr ⟨rfl, rfl⟩, hGvne.ne.symm⟩
    · exact Or.inl (Or.inl ⟨hGxy, hxOld, hyOld⟩)
  · intro hxy
    rcases hxy with (hOld | hswEdge) | hneEdge
    · exact ⟨hOld.1,
        hsucc.symm ▸ Finset.mem_insert_of_mem hOld.2.1,
        hsucc.symm ▸ Finset.mem_insert_of_mem hOld.2.2⟩
    · rcases (SimpleGraph.edge_adj v sw x y).mp hswEdge with
        ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact ⟨hGvsw,
          hsucc.symm ▸ Finset.mem_insert_self _ _,
          hsucc.symm ▸ Finset.mem_insert_of_mem hswOld⟩
      · exact ⟨hGvsw.symm,
          hsucc.symm ▸ Finset.mem_insert_of_mem hswOld,
          hsucc.symm ▸ Finset.mem_insert_self _ _⟩
    · rcases (SimpleGraph.edge_adj v ne x y).mp hneEdge with
        ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact ⟨hGvne,
          hsucc.symm ▸ Finset.mem_insert_self _ _,
          hsucc.symm ▸ Finset.mem_insert_of_mem hneOld⟩
      · exact ⟨hGvne.symm,
          hsucc.symm ▸ Finset.mem_insert_of_mem hneOld,
          hsucc.symm ▸ Finset.mem_insert_self _ _⟩
end SquareMaximality.Dual
