-- Prove2me | solution 1 for Matrix.vecMulVec_star_toEuclideanLin_eq_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:11.015483+00:00
-- url     : https://prove2.me/submissions/e75b7348-4458-4753-97f0-110448860f75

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
    (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    (Matrix.vecMulVec u (star v)).toEuclideanLin =
      (InnerProductSpace.rankOne 𝕜 u v).toLinearMap := by
  have h :=
    congrArg Matrix.toEuclideanLin
      (InnerProductSpace.symm_toEuclideanLin_rankOne (𝕜 := 𝕜) u v)
  simpa using h.symm
end Matrix
