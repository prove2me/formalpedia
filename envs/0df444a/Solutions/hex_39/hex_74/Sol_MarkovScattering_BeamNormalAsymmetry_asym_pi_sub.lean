-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.asym_pi_sub
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:21:03.422025+00:00
-- url     : https://prove2.me/submissions/d6f37304-abcc-4f59-aeed-887829a54453

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
namespace MarkovScattering.BeamNormalAsymmetry
lemma aa_pi_sub (θ : ℝ) : aa (π - θ) = dd θ := by
  unfold aa dd; rw [Real.cos_pi_sub]; ring

lemma dd_pi_sub (θ : ℝ) : dd (π - θ) = aa θ := by
  unfold aa dd; rw [Real.cos_pi_sub]; ring

/-- Statement 2 (any mass): the numerator is odd under `θ ↦ π - θ`. -/
theorem numer_pi_sub (κ θ : ℝ) : numer κ (π - θ) = - numer κ θ := by
  unfold numer
  rw [aa_pi_sub, dd_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub]; ring

lemma W_pi_sub (κ θ : ℝ) : W κ (π - θ) = W κ θ := by
  unfold W retOdds; rw [Real.sin_pi_sub]

/-- Statement 2 (any mass): `G(κ, π - θ) = -G(κ, θ)`. -/
theorem G_pi_sub (κ θ : ℝ) : G κ (π - θ) = - G κ θ := by
  unfold G
  rw [numer_pi_sub, W_pi_sub, Real.sin_pi_sub]; ring
end MarkovScattering.BeamNormalAsymmetry

theorem solution (κ θ : ℝ) : asym κ (π - θ) = - asym κ θ := by
  unfold asym; rw [G_pi_sub]; ring
