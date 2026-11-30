-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.linear_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:31.606682+00:00
-- url     : https://prove2.me/submissions/e2f4145f-1aa2-4cfb-96b0-4388a15e5198

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_61.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_exists_small_fraction
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
theorem _root_.solution {M : Type*} [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (ex : F → M) {r : ℝ} (hr : 0 < r)
    (hinj : ∀ w ∈ ball (0 : F) r, ∀ w' ∈ ball (0 : F) r, ex w = ex w' → w = w')
    (h h' : E →ₗ[ℂ] F) (H : ∀ z, ex (h z) = ex (h' z)) : h = h' := by
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by
    simpa using (LinearMap.continuous_of_finiteDimensional h).tendsto 0
  have ht' : Tendsto h' (𝓝 0) (𝓝 0) := by
    simpa using (LinearMap.continuous_of_finiteDimensional h').tendsto 0
  have hU := (ht.eventually_mem (ball_mem_nhds (0 : F) hr)).and
    (ht'.eventually_mem (ball_mem_nhds (0 : F) hr))
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp hU
  refine LinearMap.ext fun z => ?_
  obtain ⟨N, hNpos, hN⟩ := exists_small_fraction z hδ
  have hNc : (N : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hNpos.ne')
  have hm := hδU (show dist ((N : ℂ)⁻¹ • z) 0 < δ by rwa [dist_zero_right])
  have heq := hinj _ hm.1 _ hm.2 (H _)
  rw [map_smul, map_smul] at heq
  exact smul_right_injective F hNc heq
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
