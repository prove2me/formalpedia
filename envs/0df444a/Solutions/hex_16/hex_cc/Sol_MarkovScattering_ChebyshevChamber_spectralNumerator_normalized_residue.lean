-- Prove2me | solution 1 for MarkovScattering.ChebyshevChamber.spectralNumerator_normalized_residue
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:38:17.411508+00:00
-- url     : https://prove2.me/submissions/d4da1200-88bc-4895-af7e-e1f4e68321aa

import Theorems.hex_9d.hex_e9.Thm_MarkovScattering_ChebyshevChamber_normalizedAngleDensity_residue_limit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Definitions.hex_cb.hex_c5.Def_MarkovScattering_ChebyshevChamberResidue
import Definitions.hex_4c.hex_c8.Def_MarkovScattering_ChebyshevChamberCoefficients

open Filter Topology Polynomial Polynomial.Chebyshev Real MarkovScattering.ChebyshevChamber

private theorem cos_ne_zero_of_sin_eq_zero {x : ℝ} (h : sin x = 0) : cos x ≠ 0 := by
  intro hz
  have hunit := sin_sq_add_cos_sq x
  rw [h, hz] at hunit
  norm_num at hunit

theorem solution (d a b : ℤ) (hd : 3 ≤ d)
    (θ₀ : ℝ) (hcut : sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) = 0) :
    Tendsto (fun θ => (θ - θ₀) * normalizedAngleDensity d (spectralNumerator d a b) θ)
      (𝓝[≠] θ₀)
      (𝓝 ((spectralNumerator d a b (cos (((d - 1 : ℤ) : ℝ) * θ₀)) (cos ((d : ℝ) * θ₀)) *
          sin (((d - 1 : ℤ) : ℝ) * θ₀) * sin ((d : ℝ) * θ₀)) /
        ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀)))) := by
  refine normalizedAngleDensity_residue_limit d (by omega) _ θ₀ ?_ hcut ?_
  · have hx : Continuous (fun θ : ℝ => cos (((d - 1 : ℤ) : ℝ) * θ)) :=
      continuous_cos.comp (continuous_const.mul continuous_id)
    have hy : Continuous (fun θ : ℝ => cos ((d : ℝ) * θ)) :=
      continuous_cos.comp (continuous_const.mul continuous_id)
    apply Continuous.continuousAt
    unfold spectralNumerator
    apply continuous_const.mul
    apply continuous_finsetSum
    intro k _
    unfold modePolynomial
    exact continuous_const.mul
      (((U ℝ (k.1 - 1)).continuous.comp hx).mul ((U ℝ (k.2 - 1)).continuous.comp hy))
  · have hm : ((d - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
    have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero hm hn) (cos_ne_zero_of_sin_eq_zero hcut)
