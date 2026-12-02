-- Prove2me | Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
-- name    : SquareMaximality_Dual_BoundaryDeterminants
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:45:02.416575+00:00
-- url     : https://prove2.me/theorems/ff15b567-f63a-57bf-9513-dede210d8278
-- title:
--   Boundary Determinants
-- statement:
--   Definitions and structural lemmas for Boundary Determinants, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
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
def boundedFaceEquivFaceIndices (R S : ℕ) :
    BoundedFace (R + 1) (S + 1) ≃
      {z // z ∈ Boundary.faceIndices R S} where
  toFun f := ⟨(f.1.1, f.2.1), by
    rw [Boundary.mem_faceIndices]
    constructor <;> omega⟩
  invFun z :=
    (⟨z.1.1, by
      have hz := Boundary.mem_faceIndices.mp z.2
      omega⟩,
     ⟨z.1.2, by
      have hz := Boundary.mem_faceIndices.mp z.2
      omega⟩)
  left_inv f := by
    apply Prod.ext <;> apply Fin.ext <;> rfl
  right_inv z := by
    apply Subtype.ext
    rfl
@[simp] theorem boundedFaceEquivFaceIndices_apply_val
    (R S : ℕ) (f : BoundedFace (R + 1) (S + 1)) :
    (boundedFaceEquivFaceIndices R S f).1 = (f.1.1, f.2.1) :=
  rfl
noncomputable def awayNoneEquiv (α : Type*) :
    {v : Option α // v ≠ none} ≃ α := by
  classical
  exact ((Equiv.optionSubtype (none : Option α))
    ⟨Equiv.refl (Option α), rfl⟩).symm
@[simp] theorem some_awayNoneEquiv (α : Type*)
    (v : {v : Option α // v ≠ none}) :
    some (awayNoneEquiv α v) = v.1 := by
  classical
  exact Equiv.optionSubtype_apply_symm_apply
    (none : Option α) ⟨Equiv.refl (Option α), rfl⟩ v
noncomputable def dualAwayExteriorEquivFaceIndices (R S : ℕ) :
    LabeledMultigraph.AwayFrom
        (none : RectangleDualVertex (R + 1) (S + 1)) ≃
      {z // z ∈ Boundary.faceIndices R S} :=
  (awayNoneEquiv (BoundedFace (R + 1) (S + 1))).trans
    (boundedFaceEquivFaceIndices R S)
@[simp] theorem dualAwayExteriorEquivFaceIndices_apply_val
    (R S : ℕ)
    (v : LabeledMultigraph.AwayFrom
      (none : RectangleDualVertex (R + 1) (S + 1))) :
    (dualAwayExteriorEquivFaceIndices R S v).1 =
      ((awayNoneEquiv (BoundedFace (R + 1) (S + 1)) v).1.1,
       (awayNoneEquiv (BoundedFace (R + 1) (S + 1)) v).2.1) :=
  rfl
theorem horizontalEdge_ext {r s : ℕ} {e e' : HorizontalEdge r s}
    (hx : e.x = e'.x) (hy : e.y = e'.y) : e = e' := by
  cases e with
  | mk ex ey =>
      cases e' with
      | mk ex' ey' =>
          cases hx
          cases hy
          rfl
theorem verticalEdge_ext {r s : ℕ} {e e' : VerticalEdge r s}
    (hx : e.x = e'.x) (hy : e.y = e'.y) : e = e' := by
  cases e with
  | mk ex ey =>
      cases e' with
      | mk ex' ey' =>
          cases hx
          cases hy
          rfl
abbrev IncidentLabel {V E : Type*} (G : LabeledMultigraph V E) (u : V) :=
  {e : E // u ∈ G.ends e}
theorem otherEndpoint_unique {V E : Type*}
    (G : LabeledMultigraph V E) {e : E} {u v w : V}
    (hv : G.IsLink e u v) (hw : G.IsLink e u w) : v = w := by
  have h : s(u, v) = s(u, w) := hv.symm.trans hw
  rcases Sym2.eq_iff.mp h with ⟨_, hvw⟩ | ⟨huw, hvu⟩
  · exact hvw
  · exact hvu.trans huw
noncomputable def sigmaLinkEdgeEquivIncidentLabel {V E : Type*}
    (G : LabeledMultigraph V E) (u : V) :
    (Σ v, G.LinkEdge u v) ≃ IncidentLabel G u :=
  Equiv.ofBijective
    (fun x => ⟨x.2.1, by
      rw [x.2.2]
      exact Sym2.mem_mk_left u x.1⟩)
    ⟨by
      rintro ⟨v, ⟨e, he⟩⟩ ⟨w, ⟨e', he'⟩⟩ h
      have heq : e = e' := congrArg Subtype.val h
      subst e'
      have hvw : v = w := otherEndpoint_unique G he he'
      subst w
      rfl,
    by
      rintro ⟨e, he⟩
      rcases Sym2.mem_iff_exists.mp he with ⟨v, hv⟩
      refine ⟨⟨v, ⟨e, hv⟩⟩, ?_⟩
      apply Subtype.ext
      rfl⟩
inductive FaceSide
  | south | north | west | east
deriving DecidableEq
instance : Fintype FaceSide := ⟨{.south, .north, .west, .east}, by rintro (_ | _ | _ | _) <;> decide⟩
def faceSideEdge {R S : ℕ} (f : BoundedFace (R + 1) (S + 1)) :
    FaceSide → RectangleEdge (R + 1) (S + 1)
  | .south => .horizontal
      ⟨f.1, ⟨f.2.1, by have := f.2.2; omega⟩⟩
  | .north => .horizontal
      ⟨f.1, ⟨f.2.1 + 1, by have := f.2.2; omega⟩⟩
  | .west => .vertical
      ⟨⟨f.1.1, by have := f.1.2; omega⟩, f.2⟩
  | .east => .vertical
      ⟨⟨f.1.1 + 1, by have := f.1.2; omega⟩, f.2⟩
theorem faceSideEdge_incident {R S : ℕ}
    (f : BoundedFace (R + 1) (S + 1)) (d : FaceSide) :
    some f ∈ (rectangleDual (R + 1) (S + 1)).ends (faceSideEdge f d) := by
  cases d with
  | south =>
      rw [faceSideEdge, rectangleDual_horizontal_ends, Sym2.mem_iff]
      right
      simp [horizontalAbove]
  | north =>
      rw [faceSideEdge, rectangleDual_horizontal_ends, Sym2.mem_iff]
      left
      simp [horizontalBelow]
  | west =>
      rw [faceSideEdge, rectangleDual_vertical_ends, Sym2.mem_iff]
      right
      simp [verticalRight]
  | east =>
      rw [faceSideEdge, rectangleDual_vertical_ends, Sym2.mem_iff]
      left
      simp [verticalLeft]
theorem faceSideEdge_injective {R S : ℕ}
    (f : BoundedFace (R + 1) (S + 1)) :
    Function.Injective (faceSideEdge f) := by
  intro d d' h
  cases d <;> cases d' <;> try rfl
  all_goals
    exfalso
    simp [faceSideEdge, Fin.ext_iff] at h
theorem faceSideEdge_surjective_incident {R S : ℕ}
    (f : BoundedFace (R + 1) (S + 1))
    (e : IncidentLabel (rectangleDual (R + 1) (S + 1)) (some f)) :
    ∃ d, faceSideEdge f d = e.1 := by
  rcases e with ⟨e, he⟩
  cases e with
  | horizontal e =>
      change some f ∈ s(horizontalBelow e, horizontalAbove e) at he
      rw [Sym2.mem_iff] at he
      rcases he with hbelow | habove
      · by_cases hy0 : e.y.1 = 0
        · rw [horizontalBelow, dif_pos hy0] at hbelow
          cases hbelow
        · rw [horizontalBelow, dif_neg hy0] at hbelow
          have hface := Option.some_injective _ hbelow
          refine ⟨.north, congrArg RectangleEdge.horizontal ?_⟩
          apply horizontalEdge_ext
          · exact congrArg Prod.fst hface
          · apply Fin.ext
            change f.2.1 + 1 = e.y.1
            have h := congrArg (fun p => p.2.1) hface
            have hypos : 0 < e.y.1 := Nat.pos_of_ne_zero hy0
            dsimp only at h
            omega
      · by_cases hytop : e.y.1 + 1 < S + 1
        · rw [horizontalAbove, dif_pos hytop] at habove
          have hface := Option.some_injective _ habove
          refine ⟨.south, congrArg RectangleEdge.horizontal ?_⟩
          apply horizontalEdge_ext
          · exact congrArg Prod.fst hface
          · apply Fin.ext
            exact congrArg (fun p => p.2.1) hface
        · rw [horizontalAbove, dif_neg hytop] at habove
          cases habove
  | vertical e =>
      change some f ∈ s(verticalLeft e, verticalRight e) at he
      rw [Sym2.mem_iff] at he
      rcases he with hleft | hright
      · by_cases hx0 : e.x.1 = 0
        · rw [verticalLeft, dif_pos hx0] at hleft
          cases hleft
        · rw [verticalLeft, dif_neg hx0] at hleft
          have hface := Option.some_injective _ hleft
          refine ⟨.east, congrArg RectangleEdge.vertical ?_⟩
          apply verticalEdge_ext
          · apply Fin.ext
            change f.1.1 + 1 = e.x.1
            have h := congrArg (fun p => p.1.1) hface
            have hxpos : 0 < e.x.1 := Nat.pos_of_ne_zero hx0
            dsimp only at h
            omega
          · exact congrArg Prod.snd hface
      · by_cases hxright : e.x.1 + 1 < R + 1
        · rw [verticalRight, dif_pos hxright] at hright
          have hface := Option.some_injective _ hright
          refine ⟨.west, congrArg RectangleEdge.vertical ?_⟩
          apply verticalEdge_ext
          · apply Fin.ext
            exact congrArg (fun p => p.1.1) hface
          · exact congrArg Prod.snd hface
        · rw [verticalRight, dif_neg hxright] at hright
          cases hright
noncomputable def faceSideEquivIncidentLabel {R S : ℕ}
    (f : BoundedFace (R + 1) (S + 1)) :
    FaceSide ≃ IncidentLabel (rectangleDual (R + 1) (S + 1)) (some f) :=
  Equiv.ofBijective
    (fun d => ⟨faceSideEdge f d, faceSideEdge_incident f d⟩)
    ⟨fun _ _ h => faceSideEdge_injective f (congrArg Subtype.val h),
      fun e => by
        rcases faceSideEdge_surjective_incident f e with ⟨d, hd⟩
        exact ⟨d, Subtype.ext hd⟩⟩
@[simp] theorem natCard_faceSide : Nat.card FaceSide = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide
noncomputable def rectangleDualFaceLaplacianInt (R S : ℕ) :
    Matrix {z // z ∈ Boundary.faceIndices R S}
      {z // z ∈ Boundary.faceIndices R S} ℤ :=
  Matrix.reindex (dualAwayExteriorEquivFaceIndices R S)
    (dualAwayExteriorEquivFaceIndices R S)
    ((rectangleDual (R + 1) (S + 1)).reducedLaplacian ℤ none)
noncomputable section BoundaryContraction
abbrev SimpleSpanningTreeType {V : Type*} (G : SimpleGraph V) :=
  {T : SimpleGraph V // T ≤ G ∧ T.IsTree}
abbrev canonicalBoundaryNaturalVacancies (R S : ℕ) (A : Finset Point) :=
  Boundary.boundaryVacancies R S (Boundary.encodedVacancies R S A)
def canonicalBoundaryDualEdges (R S : ℕ) (A : Finset Point) :
    Finset (RectangleEdge (R + 1) (S + 1)) :=
  vacancyDualEdges (canonicalBoundaryPrimal R S A)
def canonicalBoundaryContractedDual (R S : ℕ) (A : Finset Point) :=
  (rectangleDual (R + 1) (S + 1)).contract
    (canonicalBoundaryDualEdges R S A)
abbrev CanonicalBoundaryContractedVertex (R S : ℕ) (A : Finset Point) :=
  ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
    (canonicalBoundaryDualEdges R S A :
      Set (RectangleEdge (R + 1) (S + 1)))).ConnectedComponent
def canonicalBoundaryContractionRoot (R S : ℕ) (A : Finset Point) :
    CanonicalBoundaryContractedVertex R S A :=
  (rectangleDual (R + 1) (S + 1)).contractionMap
    (canonicalBoundaryDualEdges R S A) none
abbrev CanonicalBoundaryUnmarkedFace (R S : ℕ) (A : Finset Point) :=
  {z // z ∈ Boundary.unmarkedFaces R S
    (canonicalBoundaryNaturalVacancies R S A)}
noncomputable local instance canonicalBoundaryContractedVertexFintype
    (R S : ℕ) (A : Finset Point) :
    Fintype (CanonicalBoundaryContractedVertex R S A) := by
  classical
  exact SimpleGraph.instFintypeConnectedComponent _
noncomputable local instance canonicalBoundaryContractedVertexDecidableEq
    (R S : ℕ) (A : Finset Point) :
    DecidableEq (CanonicalBoundaryContractedVertex R S A) :=
  Classical.decEq _
structure BoundaryContractionPresentation (R S : ℕ) (A : Finset Point) where
  componentEquiv : CanonicalBoundaryContractedVertex R S A ≃
    Option (CanonicalBoundaryUnmarkedFace R S A)
  root_eq : componentEquiv (canonicalBoundaryContractionRoot R S A) = none
  degree_face : ∀ z : CanonicalBoundaryUnmarkedFace R S A,
    (canonicalBoundaryContractedDual R S A).degree
      (componentEquiv.symm (some z)) = 4
  adjacency_face : ∀ z w : CanonicalBoundaryUnmarkedFace R S A,
    (canonicalBoundaryContractedDual R S A).adjacencyMultiplicity
      (componentEquiv.symm (some z)) (componentEquiv.symm (some w)) =
        if Boundary.natManhattanDist z.1 w.1 = 1 then 1 else 0
structure BoundaryPlanarTreeComplement (R S : ℕ) (A : Finset Point) where
  rectangleTreeEquiv :
    SimpleSpanningTreeType
      (inducedGrid (rectangle 0 0 (R + 1) (S + 1))) ≃
      (rectangleDual (R + 1) (S + 1)).SpanningTree
  vacancyTreeEquiv :
    SimpleSpanningTreeType
      (inducedGrid (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalBoundary R S A)) ≃
      (canonicalBoundaryContractedDual R S A).SpanningTree
  contraction : BoundaryContractionPresentation R S A
def awayRootEquivOfOption {C U : Type*} (e : C ≃ Option U) (root : C)
    (hroot : e root = none) : {c : C // c ≠ root} ≃ U :=
  (e.subtypeEquiv fun c => by
    simpa [hroot] using
      (e.injective.ne_iff : e c ≠ e root ↔ c ≠ root).symm).trans
      (awayNoneEquiv U)
def canonicalBoundaryFaceLaplacianInt (R S : ℕ) (A : Finset Point)
    (p : BoundaryContractionPresentation R S A) :
    Matrix (CanonicalBoundaryUnmarkedFace R S A)
      (CanonicalBoundaryUnmarkedFace R S A) ℤ :=
  let e := awayRootEquivOfOption p.componentEquiv
    (canonicalBoundaryContractionRoot R S A) p.root_eq
  Matrix.reindex e e
    ((canonicalBoundaryContractedDual R S A).reducedLaplacian ℤ
      (canonicalBoundaryContractionRoot R S A))
end BoundaryContraction
end Dual
end SquareMaximality


