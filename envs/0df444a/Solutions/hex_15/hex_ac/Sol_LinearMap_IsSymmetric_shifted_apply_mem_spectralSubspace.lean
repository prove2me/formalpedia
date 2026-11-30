-- Prove2me | solution 1 for LinearMap.IsSymmetric.shifted_apply_mem_spectralSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:40.746218+00:00
-- url     : https://prove2.me/submissions/c262de5e-9cde-494b-9aca-18a7df655286

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_8a.hex_58.Thm_LinearMap_IsSymmetric_map_mem_spectralSubspace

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
theorem _root_.solution {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) (c : ℝ) {x : E}
    (hx : x ∈ hA.spectralSubspace hn I) :
    (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) x ∈
      hA.spectralSubspace hn I := by
  let S : Submodule 𝕜 E := hA.spectralSubspace hn I
  exact S.sub_mem (hA.map_mem_spectralSubspace hn I hx) (S.smul_mem (c : 𝕜) hx)
end LinearMap.IsSymmetric
