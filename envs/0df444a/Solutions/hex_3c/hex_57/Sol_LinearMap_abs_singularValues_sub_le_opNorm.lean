-- Prove2me | solution 1 for LinearMap.abs_singularValues_sub_le_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:19.210816+00:00
-- url     : https://prove2.me/submissions/02fb1bf7-8083-4a2c-813d-33b24ece38aa

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_fd.hex_d0.Thm_LinearMap_norm_toContinuousLinearMap_sub_rev
import Theorems.hex_ff.hex_62.Thm_LinearMap_singularValues_sub_le_opNorm

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (A B : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    |A.singularValues i - B.singularValues i| ≤ ‖(A - B).toContinuousLinearMap‖ := by
  rw [abs_sub_le_iff]
  constructor
  · exact singularValues_sub_le_opNorm A B hn i
  · have h := singularValues_sub_le_opNorm B A hn i
    rw [norm_toContinuousLinearMap_sub_rev A B] at h
    exact h
end LinearMap
