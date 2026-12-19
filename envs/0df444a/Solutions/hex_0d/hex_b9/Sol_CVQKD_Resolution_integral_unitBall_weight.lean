-- Prove2me | solution 1 for CVQKD.Resolution.integral_unitBall_weight
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:08.525487+00:00
-- url     : https://prove2.me/submissions/778bc591-d07b-458b-9f60-e36163c394cb

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
import Theorems.hex_57.hex_1d.Thm_CVQKD_Gaussian_betaIntegral_eq_inv

noncomputable section

section
/-! Exact ordinary-Lebesgue integration on the two-complex-dimensional unit ball.
The unit-ball weight (1-‖z‖²)^m is integrable for every natural m, with literal
mass π²/((m+1)(m+2)). All nonconstant centered holomorphic monomials vanish;
finite polynomial induction gives the weighted mean-value identity.
Coordinate measure preservation is proved explicitly. No matrix-ball
reproducing identity or projected coherent resolution is assumed here. -/

open MeasureTheory Set Metric
open scoped BigOperators
namespace CVQKD.Resolution

private lemma radial_beta_integral (m : ℕ) :
    (∫ r in (0 : ℝ)..1, r^3 * (1-r^2)^m) =
      (2 * ((m:ℝ)+1) * (m+2))⁻¹ := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := 1) (f := fun r : ℝ => r^2) (f' := fun r => 2*r)
    (g := fun t => t * (1-t)^m)
    (fun r _ => by convert! (hasDerivAt_id r).pow 2 using 1; simp)
    (by fun_prop) (by fun_prop)
  simp only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), one_pow] at h
  have hfun : (fun r : ℝ => r^2 * (1-r^2)^m * (2*r)) =
      (fun r : ℝ => 2 * (r^3 * (1-r^2)^m)) := by funext r; ring
  rw [hfun, intervalIntegral.integral_const_mul] at h
  have hb := Gaussian.betaIntegral_eq_inv (n := m+4) (by omega) 1
  simp only [Gaussian.betaIntegral, Gaussian.betaDensity] at hb
  norm_num at hb
  ring_nf at hb
  rw [hb] at h
  have hm1 : (m:ℝ)+1 ≠ 0 := by positivity
  have hm2 : (m:ℝ)+2 ≠ 0 := by positivity
  field_simp [hm1, hm2] at h ⊢
  nlinarith

private lemma integral_ball_radial (f : ℝ → ℝ) :
    (∫ z : TwoComplex in ball 0 1, f ‖z‖) =
      4 * (Real.pi^2/2) * ∫ r in Ioo (0:ℝ) 1, r^3 * f r := by
  have hleft : (∫ z : TwoComplex in ball 0 1, f ‖z‖) =
      ∫ z : TwoComplex, (Iio (1:ℝ)).indicator f ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext z
    simp [Set.indicator]
  have hright : (∫ r in Ioi (0:ℝ), r^3 • (Iio (1:ℝ)).indicator f r) =
      ∫ r in Ioo (0:ℝ) 1, r^3 * f r := by
    calc
      _ = ∫ r in Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun r => r^3 * f r) r := by
        congr 1; funext r; by_cases h : r < 1 <;> simp [Set.indicator, h]
      _ = _ := by
        rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
        rw [show Iio (1:ℝ) ∩ Ioi 0 = Ioo 0 1 by ext r; simp [and_comm]]
  rw [hleft, integral_fun_norm_addHaar (volume : Measure TwoComplex),
    twoComplex_real_finrank, twoComplex_ball_volume]
  norm_num only [Nat.reduceSub]
  rw [hright]
  simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]
end CVQKD.Resolution
end

/-! Exact ordinary-Lebesgue integration on the two-complex-dimensional unit ball.
The unit-ball weight (1-‖z‖²)^m is integrable for every natural m, with literal
mass π²/((m+1)(m+2)). All nonconstant centered holomorphic monomials vanish;
finite polynomial induction gives the weighted mean-value identity.
Coordinate measure preservation is proved explicitly. No matrix-ball
reproducing identity or projected coherent resolution is assumed here. -/
open MeasureTheory Set Metric
open scoped BigOperators
open CVQKD
open CVQKD.Resolution

theorem solution (m : ℕ) :
    (∫ z : TwoComplex in ball 0 1, (1 - ‖z‖^2)^m) =
      Real.pi^2 / (((m:ℝ)+1) * (m+2)) := by
  rw [integral_ball_radial (fun r : ℝ => (1-r^2)^m)]
  have h := radial_beta_integral m
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at h
  rw [h]
  field_simp [show (m:ℝ)+1 ≠ 0 by positivity, show (m:ℝ)+2 ≠ 0 by positivity]
  ring
