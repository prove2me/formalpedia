-- Prove2me | solution 1 for Matrix.injective_toEuclideanLin_iff_singularValues_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:35.178704+00:00
-- url     : https://prove2.me/submissions/f83ebae4-12af-4831-ba2e-bca922dec206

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
    Function.Injective A.toEuclideanLin ↔ ∀ i < Fintype.card n, 0 < A.singularValues i := by
  simpa [finrank_euclideanSpace]
    using A.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos
end Matrix
