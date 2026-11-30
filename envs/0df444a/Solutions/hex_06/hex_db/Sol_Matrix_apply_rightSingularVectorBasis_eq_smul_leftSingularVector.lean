-- Prove2me | solution 1 for Matrix.apply_rightSingularVectorBasis_eq_smul_leftSingularVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:42:47.232837+00:00
-- url     : https://prove2.me/submissions/e18f26f9-548a-4b84-8a95-486049f2e749

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i ≠ 0) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) =
      ((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i := by
  unfold leftSingularVector
  rw [smul_smul]
  have hci : ((A.singularValues i : ℝ) : 𝕜) ≠ 0 := by
    simpa only [ne_eq, RCLike.ofReal_eq_zero] using hi
  rw [mul_inv_cancel₀ hci]
  simp
end Matrix
