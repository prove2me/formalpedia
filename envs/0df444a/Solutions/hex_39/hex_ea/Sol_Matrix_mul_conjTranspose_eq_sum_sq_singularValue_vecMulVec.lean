-- Prove2me | solution 1 for Matrix.mul_conjTranspose_eq_sum_sq_singularValue_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:56.131151+00:00
-- url     : https://prove2.me/submissions/c11392c9-9c3f-4245-8105-2d6c5346f4e2

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_1d.hex_fd.Thm_Matrix_vecMulVec_star_toEuclideanLin_eq_rankOne
import Theorems.hex_a0.hex_27.Thm_Matrix_mul_conjTranspose_toEuclideanLin
import Theorems.hex_43.hex_5b.Thm_Matrix_self_adjoint_apply_eq_sum_sq_singularValue_leftRankOne
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution [DecidableEq m]
    (A : Matrix m n 𝕜) :
    A * Aᴴ =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i ^ 2 : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.leftSingularVector i) (star (A.leftSingularVector i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro y
  rw [A.mul_conjTranspose_toEuclideanLin]
  rw [A.self_adjoint_apply_eq_sum_sq_singularValue_leftRankOne y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_star_toEuclideanLin_eq_rankOne]
  rfl
end Matrix
