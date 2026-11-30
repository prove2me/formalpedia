-- Prove2me | solution 1 for Matrix.singularValues_eq_zero_iff_le_finrank_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:29.616334+00:00
-- url     : https://prove2.me/submissions/87f371b8-32d4-434d-baf3-ebd099d32c27

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution (A : Matrix m n 𝕜) {i : ℕ} :
    A.singularValues i = 0 ↔ finrank 𝕜 A.toEuclideanLin.range ≤ i :=
  A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range
end Matrix
