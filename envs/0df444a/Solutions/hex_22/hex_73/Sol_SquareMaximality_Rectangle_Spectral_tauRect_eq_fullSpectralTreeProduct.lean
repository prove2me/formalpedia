-- Prove2me | solution 1 for SquareMaximality.Rectangle.Spectral.tauRect_eq_fullSpectralTreeProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:10:36.524878+00:00
-- url     : https://prove2.me/submissions/7005f860-5e13-4fe1-ba2c-fec2914ab0d9

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Theorems.hex_cd.hex_97.Thm_SquareMaximality_Rectangle_Spectral_pathCosineBasis_apply
import Theorems.hex_e5.hex_9d.Thm_SquareMaximality_Rectangle_Spectral_rectangleCosineBasis_apply
import Theorems.hex_7c.hex_4b.Thm_SquareMaximality_Rectangle_Spectral_rectangleLaplacian_charpoly_coeff_one
import Theorems.hex_b3.hex_a5.Thm_SquareMaximality_Rectangle_Spectral_rectangleLaplacian_charpoly_coeff_one_eq_tau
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
import Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
import Theorems.hex_60.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_diagonal
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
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
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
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
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


attribute [local simp] SquareMaximality.Rectangle.Spectral.pathCosineBasis_apply
attribute [local simp] SquareMaximality.Rectangle.Spectral.rectangleCosineBasis_apply
section
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
@[simp] private theorem rectangleTensorEquiv_tmul (a t : ℕ)
    (f : Fin a → ℝ) (g : Fin t → ℝ) (p : Fin a × Fin t) :
    rectangleTensorEquiv a t (f ⊗ₜ[ℝ] g) p = f p.1 * g p.2 := by
  simp [rectangleTensorEquiv, uncurryLinearEquiv, mul_comm]
end
end SquareMaximality.Rectangle.Spectral
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable
namespace SquareMaximality.Rectangle.Spectral
theorem _root_.solution
    (hMatrixTree : RectangleCofactorInput) {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t) :
    (tauRect a t : ℝ) = fullSpectralTreeProduct a t := by
  have hcompare :=
    (rectangleLaplacian_charpoly_coeff_one ha ht).symm.trans
      (rectangleLaplacian_charpoly_coeff_one_eq_tau hMatrixTree ha ht)
  have hsign : (-1 : ℝ) ^ (a * t - 1) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have hproduct :
      ((a * t : ℕ) : ℝ) * (tauRect a t : ℝ) =
        zeroRowProduct t *
          ∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j := by
    symm
    apply mul_left_cancel₀ hsign
    simpa only [mul_assoc] using hcompare
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  have hvertices : (a : ℝ) * (t : ℝ) ≠ 0 := mul_ne_zero ha0 ht0
  rw [fullSpectralTreeProduct]
  calc
    (tauRect a t : ℝ) =
        ((a : ℝ) * (t : ℝ))⁻¹ *
          ((a : ℝ) * (t : ℝ) * (tauRect a t : ℝ)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hvertices, one_mul]
    _ = ((a : ℝ) * (t : ℝ))⁻¹ *
          (zeroRowProduct t *
            ∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j) := by
          rw [← Nat.cast_mul, hproduct]
    _ = ((a : ℝ) * (t : ℝ))⁻¹ * zeroRowProduct t *
          ∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j := by
          rw [mul_assoc]
end SquareMaximality.Rectangle.Spectral
