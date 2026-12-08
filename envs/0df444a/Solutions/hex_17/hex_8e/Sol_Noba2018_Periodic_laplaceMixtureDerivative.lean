-- Prove2me | solution 1 for Noba2018.Periodic.laplaceMixtureDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:02:40.196855+00:00
-- url     : https://prove2.me/submissions/1b61b8bb-60a6-4bbb-9d73-4ffc89d3afc0

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The exponentially tilted polynomial moments of a finite positive mixing
measure can be differentiated on the positive half-line at every order. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ∫ t in Ioi (0 : ℝ), t^n*Real.exp (-y*t) ∂μ)
      (-(∫ t in Ioi (0 : ℝ), t^(n+1)*Real.exp (-x*t) ∂μ)) x ∧
    IntegrableOn (fun t => t^n*Real.exp (-x*t)) (Ioi 0) μ := by
  let ν := μ.restrict (Ioi (0 : ℝ))
  let a := x/2
  have ha : 0 < a := half_pos hx
  have hax : a < x := by dsimp [a]; linarith
  have haes : ∀ᵐ t ∂ν, 0 < t := ae_restrict_mem measurableSet_Ioi
  have he (m : ℕ) (y t : ℝ) (hy : a ≤ y) (ht : 0 < t) :
      t^m*Real.exp (-y*t) ≤ (m.factorial : ℝ)/a^m := by
    have H := Real.pow_div_factorial_le_exp (a*t) (mul_nonneg ha.le ht.le) m
    have hfact : 0 < (m.factorial : ℝ) := by positivity
    have H' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hfact).mp H) (Real.exp_pos (-(a*t))).le
    have hp : Real.exp (a*t)*(m.factorial : ℝ)*Real.exp (-(a*t)) = (m.factorial : ℝ) := by
      rw [mul_comm (Real.exp (a*t)),mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,mul_one]
    rw [hp] at H'
    calc
      t^m*Real.exp (-y*t) ≤ t^m*Real.exp (-a*t) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hy) ht.le)
      _ = ((a*t)^m*Real.exp (-(a*t)))/a^m := by
        rw [mul_pow,neg_mul]
        field_simp [ha.ne']
      _ ≤ _ := div_le_div_of_nonneg_right H' (pow_nonneg ha.le _)
  have hm (m : ℕ) (y : ℝ) : AEStronglyMeasurable (fun t : ℝ => t^m*Real.exp (-y*t)) ν :=
    (by fun_prop : Continuous (fun t : ℝ => t^m*Real.exp (-y*t))).aestronglyMeasurable
  have hint : IntegrableOn (fun t => t^n*Real.exp (-x*t)) (Ioi 0) μ := by
    apply (integrable_const ((n.factorial : ℝ)/a^n) (μ := ν)).mono' (hm n x)
    filter_upwards [haes] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le)]
    exact he n x t hax.le ht
  refine ⟨?_,hint⟩
  have hD (t y : ℝ) : HasDerivAt (fun y => t^n*Real.exp (-y*t)) (-(t^(n+1)*Real.exp (-y*t))) y := by
    have H : HasDerivAt (fun y => Real.exp (-y*t)) ((-t)*Real.exp (-y*t)) y := by
      have H' : HasDerivAt (fun z : ℝ => Real.exp ((-t)*z)) ((-t)*Real.exp ((-t)*y)) y := by
        simpa [id_eq,mul_comm] using (((hasDerivAt_id y).const_mul (-t)).exp)
      simpa only [neg_mul, mul_comm t] using H'
    have heq : -(t^(n+1)*Real.exp (-y*t)) = t^n*((-t)*Real.exp (-y*t)) := by
      rw [pow_succ]
      ring
    rw [heq]
    exact H.const_mul (t^n)
  have res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := fun y t => t^n*Real.exp (-y*t))
    (F' := fun y t => -(t^(n+1)*Real.exp (-y*t)))
    (bound := fun _ => ((n+1).factorial : ℝ)/a^(n+1)) (Ioi_mem_nhds hax)
    (.of_forall (hm n)) hint ((hm (n+1) x).neg)
    (haes.mono fun t ht y hy => by
      rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (Real.exp_pos _).le)]
      exact he (n+1) y t hy.le ht)
    (integrable_const _) (.of_forall fun t y _ => hD t y)
  simpa only [integral_neg] using res.2

