-- Prove2me | solution 1 for Matrix.orthonormal_leftSingularVector_of_singularValues_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:40.747875+00:00
-- url     : https://prove2.me/submissions/91253360-92d7-4279-aeb4-f5d10852f448

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_96.hex_14.Thm_Matrix_adjoint_comp_self_apply_rightSingularVectorBasis
import Theorems.hex_f7.hex_57.Thm_Matrix_norm_leftSingularVector_of_singularValues_ne_zero
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) :
    Orthonormal 𝕜
      (fun i : { i : Fin (Fintype.card n) // A.singularValues i ≠ 0 } =>
        A.leftSingularVector i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · rw [if_pos hij]
    subst j
    simp [A.norm_leftSingularVector_of_singularValues_ne_zero i.property,
      inner_self_eq_norm_sq_to_K]
  · have hne : (i : Fin (Fintype.card n)) ≠ (j : Fin (Fintype.card n)) := by
      intro hval
      exact hij (Subtype.ext hval)
    have hmap :
        inner 𝕜 (A.toEuclideanLin (A.rightSingularVectorBasis i))
            (A.toEuclideanLin (A.rightSingularVectorBasis j)) = 0 := by
      calc
        inner 𝕜 (A.toEuclideanLin (A.rightSingularVectorBasis i))
            (A.toEuclideanLin (A.rightSingularVectorBasis j)) =
            inner 𝕜 ((LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
              (A.rightSingularVectorBasis i)) (A.rightSingularVectorBasis j) := by
          rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
        _ = inner 𝕜
            (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularVectorBasis i)
            (A.rightSingularVectorBasis j) := by
          rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
        _ = 0 := by
          rw [inner_smul_left]
          simp [A.rightSingularVectorBasis.inner_eq_zero hne]
    rw [if_neg hij]
    unfold leftSingularVector
    rw [inner_smul_left, inner_smul_right, hmap]
    simp
end Matrix
