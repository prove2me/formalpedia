-- Prove2me | solution 1 for LinearMap.IsSymmetric.shifted_comp_spectralProjection_eq_spectralProjection_comp_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:56.782594+00:00
-- url     : https://prove2.me/submissions/ead888bd-e4c2-4c8f-afb9-e9f70e7fda46

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_ec.hex_ee.Thm_LinearMap_IsSymmetric_comp_spectralProjection_eq_spectralProjection_comp
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) (I : Set ℝ) (c : ℝ) :
    (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).comp (hA.spectralProjection hn I) =
      (hA.spectralProjection hn I).comp
        (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) := by
  ext x
  have hcomm := LinearMap.congr_fun
    (hA.comp_spectralProjection_eq_spectralProjection_comp hn I) x
  change
    A (hA.spectralProjection hn I x) - (c : 𝕜) • hA.spectralProjection hn I x =
      hA.spectralProjection hn I (A x - (c : 𝕜) • x)
  change A (hA.spectralProjection hn I x) = hA.spectralProjection hn I (A x) at hcomm
  rw [hcomm]
  simp [map_sub, map_smul]
end LinearMap.IsSymmetric
