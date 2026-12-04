-- Prove2me | solution 1 for killedLadderFourierJumpRateIsSublinearV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:12:49.687404+00:00
-- url     : https://prove2.me/submissions/b4b11283-a95a-47a0-bcf6-88e6a54e717e

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution
    (ν : Measure ℝ) (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) ν) :
    Tendsto (fun θ : ℝ => (∫ x, (1 - Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ))) ∂ν) / (θ : ℂ))
      (comap (fun θ : ℝ => |θ|) atTop) (𝓝 0) := by
  let l := comap (fun θ : ℝ => |θ|) atTop
  let f (θ x : ℝ) := (1 - Complex.exp (Complex.I * ((θ*x : ℝ) : ℂ))) / (θ : ℂ)
  have hL : Tendsto (fun θ : ℝ => |θ|) l atTop := tendsto_comap
  have h1 : ∀ᶠ θ : ℝ in l, 1 ≤ |θ| := hL.eventually (eventually_ge_atTop 1)
  have hN (r : ℝ) : ‖1 - Complex.exp (Complex.I * (r : ℂ))‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (r : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by norm_num [Complex.norm_exp,Complex.mul_re]
  have hA (θ x : ℝ) (ht : 1 ≤ |θ|) : ‖f θ x‖ ≤ 2 * min 1 |x| := by
    have ht' : 0 < |θ| := lt_of_lt_of_le zero_lt_one ht
    dsimp [f]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    apply (div_le_iff₀ ht').2
    rcases le_total 1 |x| with hx | hx
    · rw [min_eq_left hx]; linarith [hN (θ*x)]
    · rw [min_eq_right hx, norm_sub_rev]
      have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ*x)
      rw [Real.norm_eq_abs,abs_mul] at hh
      nlinarith [mul_nonneg (abs_nonneg x) ht'.le]
  have hpt (x : ℝ) : Tendsto (fun θ => f θ x) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) (g := fun θ : ℝ => 2 / |θ|)
    · filter_upwards [h1] with θ ht
      simpa only [f,norm_div,Complex.norm_real,Real.norm_eq_abs] using
        div_le_div_of_nonneg_right (hN (θ*x)) (abs_nonneg θ)
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hL).const_mul (2:ℝ)
  have h := tendsto_integral_filter_of_dominated_convergence (l := l) (μ := ν) (F := f)
    (f := fun _ : ℝ => (0:ℂ)) (fun x => 2*min 1 |x|)
    (Eventually.of_forall fun θ => (show Measurable (f θ) by dsimp [f]; fun_prop).aestronglyMeasurable)
    (h1.mono fun θ ht => Eventually.of_forall (fun x => hA θ x ht))
    (hν.const_mul 2) (Eventually.of_forall hpt)
  simpa only [f, integral_div, integral_zero] using h
