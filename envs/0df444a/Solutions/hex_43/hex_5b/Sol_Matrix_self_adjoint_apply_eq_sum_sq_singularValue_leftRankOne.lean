-- Prove2me | solution 1 for Matrix.self_adjoint_apply_eq_sum_sq_singularValue_leftRankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:32.48383+00:00
-- url     : https://prove2.me/submissions/84b590b3-5ead-43ab-aa79-5bbd4a483427

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_a6.hex_30.Thm_P2M_Matrix_apply_rightSingularVectorBasis_eq_smul_leftSingularVector__08baa7508bad
import Theorems.hex_b9.hex_c9.Thm_Matrix_toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 m) :
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) y =
      ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.leftSingularVector i) (A.leftSingularVector i)) y := by
  calc
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) y =
        A.toEuclideanLin (LinearMap.adjoint A.toEuclideanLin y) := rfl
    _ = ∑ i : Fin (Fintype.card n),
          A.rightSingularVectorBasis.repr (LinearMap.adjoint A.toEuclideanLin y) i •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      rw [A.toEuclideanLin_apply_eq_sum_singularValue_leftSingularVector]
    _ = ∑ i : Fin (Fintype.card n),
          inner 𝕜 (A.rightSingularVectorBasis i) (LinearMap.adjoint A.toEuclideanLin y) •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      simp only [OrthonormalBasis.repr_apply_apply]
    _ = ∑ i : Fin (Fintype.card n),
          inner 𝕜 (A.toEuclideanLin (A.rightSingularVectorBasis i)) y •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.adjoint_inner_right]
    _ = ∑ i : Fin (Fintype.card n),
          inner 𝕜 (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) y •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [A.apply_rightSingularVectorBasis_eq_smul_leftSingularVector' i]
    _ = ∑ i : Fin (Fintype.card n),
        (((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (A.leftSingularVector i) (A.leftSingularVector i)) y := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change
        inner 𝕜 (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) y •
            (((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i) =
          ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
            (inner 𝕜 (A.leftSingularVector i) y • A.leftSingularVector i)
      rw [inner_smul_left, smul_smul, smul_smul]
      simp only [RCLike.conj_ofReal, RCLike.ofReal_pow]
      rw [pow_two]
      ring_nf
end Matrix
