-- Prove2me | solution 1 for Matrix.rightSingularMatrix_mul_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:45.445565+00:00
-- url     : https://prove2.me/submissions/4ccc958f-63df-43fc-8ecc-6c7a3a1a8141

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
theorem _root_.solution (A : Matrix m n 𝕜) :
    A.rightSingularMatrix * A.rightSingularMatrixᴴ = 1 := by
  simp [rightSingularMatrix]
end Matrix
