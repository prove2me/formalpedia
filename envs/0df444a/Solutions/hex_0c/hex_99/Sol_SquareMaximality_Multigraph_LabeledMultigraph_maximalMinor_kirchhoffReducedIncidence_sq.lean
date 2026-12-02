-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.maximalMinor_kirchhoffReducedIncidence_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:28:11.828842+00:00
-- url     : https://prove2.me/submissions/4b64d825-81a1-4595-bfd9-3fe6645cbd6a

import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_f1.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_adjacencyMultiplicity
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_19.hex_f8.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_degree
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_a4.hex_1e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_laplacian
import Theorems.hex_fe.hex_35.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_reducedLaplacian
import Theorems.hex_db.hex_d5.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_spanningTreeCount
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_7e.hex_b6.Thm_SquareMaximality_Multigraph_LabeledMultigraph_extendAwayByZero_apply
import Theorems.hex_e0.hex_ee.Thm_SquareMaximality_Multigraph_LabeledMultigraph_extendAwayByZero_root
import Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
import Theorems.hex_60.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_diagonal
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_a0.hex_60.Thm_SquareMaximality_Multigraph_LabeledMultigraph_selectedIncidenceMinor_det_sq
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_adjacencyMultiplicity
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_degree
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_laplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_reducedLaplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.extendAwayByZero_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.extendAwayByZero_root
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open scoped BigOperators Matrix
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeTheoremDecidableEqE
attribute [local instance 100] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeTheoremDecidable
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution
    [Fintype V] [Fintype E] (root : V) (F : Finset E)
    (hcard : F.card = Fintype.card (AwayFrom root)) :
    GramCauchyBinet.maximalMinor (G.kirchhoffReducedIncidence root) F ^ 2 =
      if G.IsSpanningTree F then 1 else 0 := by
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  have hAway : Fintype.card (AwayFrom root) = Fintype.card V - 1 := by
    change Fintype.card {v : V // ¬v = root} = _
    rw [Fintype.card_subtype_compl]
    simp
  have hfullcard : F.card + 1 = Fintype.card V := by
    rw [hcard, hAway]
    omega
  have hsubcard : Fintype.card F = Fintype.card (AwayFrom root) := by
    simpa using hcard
  rw [GramCauchyBinet.maximalMinor, dif_pos hsubcard]
  let e : F ≃ AwayFrom root := Fintype.equivOfCardEq hsubcard
  let q : AwayFrom root ≃ F := G.awayEquivSelectedEdge root F hfullcard
  let M := G.selectedIncidenceMinor root F hfullcard
  have hmatrix :
      (G.kirchhoffReducedIncidence root).submatrix e Subtype.val =
        M.submatrix e q.symm := by
    ext i j
    simp only [M, selectedIncidenceMinor, kirchhoffReducedIncidence,
      Matrix.submatrix_apply]
    change G.kirchhoffIncidence (e i).1 j.1 =
      G.kirchhoffIncidence (e i).1 (q (q.symm j)).1
    rw [q.apply_symm_apply]
  have habs :
      |Matrix.det ((G.kirchhoffReducedIncidence root).submatrix e Subtype.val)| =
        |Matrix.det M| := by
    rw [hmatrix]
    exact Matrix.abs_det_submatrix_equiv_equiv e q.symm M
  change Matrix.det
      ((G.kirchhoffReducedIncidence root).submatrix e Subtype.val) ^ 2 = _
  calc
    Matrix.det
          ((G.kirchhoffReducedIncidence root).submatrix e Subtype.val) ^ 2 =
        |Matrix.det
          ((G.kirchhoffReducedIncidence root).submatrix e Subtype.val)| ^ 2 := by
            rw [sq_abs]
    _ = |Matrix.det M| ^ 2 := congrArg (fun z : ℤ => z ^ 2) habs
    _ = Matrix.det M ^ 2 := sq_abs _
    _ = if G.IsSpanningTree F then 1 else 0 := by
      simpa only [M] using G.selectedIncidenceMinor_det_sq root F hfullcard
end SquareMaximality.Multigraph.LabeledMultigraph
