-- Prove2me | solution 1 for LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:38.879161+00:00
-- url     : https://prove2.me/submissions/cef34440-0b47-4cd8-a6c1-659a0230cdaf

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_fd.hex_d0.Thm_LinearMap_norm_toContinuousLinearMap_sub_rev
import Theorems.hex_8d.hex_ee.Thm_LinearMap_IsSymmetric_eigenvalues_sub_le_opNorm

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank 𝕜 E = n) (i : Fin n) :
    |hA.eigenvalues hn i - hB.eigenvalues hn i| ≤
      ‖(A - B).toContinuousLinearMap‖ := by
  rw [abs_sub_le_iff]
  constructor
  · exact hA.eigenvalues_sub_le_opNorm hB hn i
  · have h := hB.eigenvalues_sub_le_opNorm hA hn i
    rw [norm_toContinuousLinearMap_sub_rev A B] at h
    exact h
end LinearMap.IsSymmetric
