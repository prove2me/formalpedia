-- Prove2me | solution 1 for SquareMaximality.Multigraph.HadamardFischer.det_principal_biUnion_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:33:02.883153+00:00
-- url     : https://prove2.me/submissions/4f672100-f1ea-4bac-95f8-b07e747b92ea

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
import Theorems.hex_5f.hex_8e.Thm_SquareMaximality_Multigraph_HadamardFischer_det_principal_union_le
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_87.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_card_spanningTrees
import Theorems.hex_cb.hex_c9.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_empty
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
import Theorems.hex_0d.hex_38.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mem_unionEdgeBlocks
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_0a.hex_5a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_spanningTreesContaining_empty
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.card_spanningTrees
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_empty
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
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mem_unionEdgeBlocks
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.spanningTreesContaining_empty
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.HadamardFischer
open scoped BigOperators Matrix MatrixOrder
namespace SquareMaximality.Multigraph.HadamardFischer
theorem _root_.solution
    {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    {K : Matrix E E ℝ} (hK : K.PosSemidef)
    (F : ι → Finset E)
    (hdisj : Pairwise fun i j => Disjoint (F i) (F j)) :
    Matrix.det (principalSubmatrix K (Finset.univ.biUnion F)) ≤
      ∏ i, Matrix.det (principalSubmatrix K (F i)) := by
  classical
  have hfinite (s : Finset ι) :
      Matrix.det (principalSubmatrix K (s.biUnion F)) ≤
        ∏ i ∈ s, Matrix.det (principalSubmatrix K (F i)) := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.prod_empty, principalSubmatrix]
        haveI : IsEmpty ((∅ : Finset ι).biUnion F) := ⟨fun ⟨_, hx⟩ => by simp at hx⟩
        rw [Matrix.det_isEmpty]
    | @insert i s hi ih =>
        have hblockDisjoint : Disjoint (F i) (s.biUnion F) := by
          rw [Finset.disjoint_left]
          intro e hei heUnion
          obtain ⟨j, hjs, hej⟩ := Finset.mem_biUnion.mp heUnion
          have hij : i ≠ j := fun hij => hi (hij ▸ hjs)
          exact (Finset.disjoint_left.mp (hdisj hij)) hei hej
        have hFi : (principalSubmatrix K (F i)).PosSemidef :=
          hK.submatrix Subtype.val
        calc
          Matrix.det (principalSubmatrix K ((insert i s).biUnion F)) =
              Matrix.det (principalSubmatrix K (F i ∪ s.biUnion F)) := by
            rw [Finset.biUnion_insert]
          _ ≤ Matrix.det (principalSubmatrix K (F i)) *
              Matrix.det (principalSubmatrix K (s.biUnion F)) :=
            det_principal_union_le hK (F i) (s.biUnion F) hblockDisjoint
          _ ≤ Matrix.det (principalSubmatrix K (F i)) *
              ∏ j ∈ s, Matrix.det (principalSubmatrix K (F j)) :=
            mul_le_mul_of_nonneg_left ih hFi.det_nonneg
          _ = ∏ j ∈ insert i s,
              Matrix.det (principalSubmatrix K (F j)) := by
            rw [Finset.prod_insert hi]
  simpa using hfinite Finset.univ
end SquareMaximality.Multigraph.HadamardFischer
