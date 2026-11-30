-- Prove2me | solution 1 for Matrix.eq_sum_singularValue_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:55.214933+00:00
-- url     : https://prove2.me/submissions/b0fa492b-ceed-4286-a020-b852e8fb924a

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_4b.hex_41.Thm_Matrix_toEuclideanLin_apply_eq_sum_singularValue_rankOne
import Theorems.hex_1d.hex_fd.Thm_Matrix_vecMulVec_star_toEuclideanLin_eq_rankOne
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) :
    A =
      ∑ i : Fin (Fintype.card n),
        ((A.singularValues i : ℝ) : 𝕜) •
          Matrix.vecMulVec (A.leftSingularVector i) (star (A.rightSingularVectorBasis i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [A.toEuclideanLin_apply_eq_sum_singularValue_rankOne x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_star_toEuclideanLin_eq_rankOne]
  rfl
end Matrix
