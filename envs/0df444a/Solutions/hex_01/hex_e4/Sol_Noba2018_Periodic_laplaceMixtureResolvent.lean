-- Prove2me | solution 1 for Noba2018.Periodic.laplaceMixtureResolvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:02:11.874483+00:00
-- url     : https://prove2.me/submissions/c3c8c2ab-3780-482f-a483-17cc5c5e16d6

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

/-- The Laplace transform of an exponential mixture is its Stieltjes mass. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 < t)
    (s : ℝ) (hs : 0 < s) :
    let M (x : ℝ) := ∫ t, Real.exp (-t*x) ∂μ
    IntegrableOn (fun x => Real.exp (-s*x)*M x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*M x) = ∫ t, (s+t)⁻¹ ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let F (x t : ℝ) := Real.exp (-s*x)*Real.exp (-t*x)
  let M (x : ℝ) := ∫ t, Real.exp (-t*x) ∂μ
  have hν : ∀ᵐ x ∂ν, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hF : Integrable (Function.uncurry F) (ν.prod μ) := by
    have H : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
    refine ((exp_neg_integrableOn_Ioi 0 hs).comp_fst μ).mono' H.aestronglyMeasurable ?_
    have he : ∀ᵐ p ∂ν.prod μ, 0 < p.1 ∧ 0 < p.2 :=
      (Measure.ae_prod_iff_ae_ae (show MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} from
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_const measurable_snd))).2 (hν.mono fun _ hx => hμ.mono fun _ ht => ⟨hx,ht⟩)
    filter_upwards [he] with p hp
    change ‖Real.exp (-s*p.1)*Real.exp (-p.2*p.1)‖ ≤ Real.exp (-s*p.1)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.2.le) hp.1.le))
  have hL (x : ℝ) : (∫ t, F x t ∂μ) = Real.exp (-s*x)*M x := by
    change (∫ t, Real.exp (-s*x)*Real.exp (-t*x) ∂μ) = _
    rw [integral_const_mul]
  change Integrable (fun x => Real.exp (-s*x)*M x) ν ∧ _
  refine ⟨?_,?_⟩
  · simpa only [Function.uncurry_apply_pair,hL] using hF.integral_prod_left
  · change (∫ x, Real.exp (-s*x)*M x ∂ν) = ∫ t, (s+t)⁻¹ ∂μ
    simp_rw [← hL]
    rw [integral_integral_swap hF]
    apply integral_congr_ae
    filter_upwards [hμ] with t ht
    have he (x : ℝ) : F x t = Real.exp (-(s+t)*x) := by
      unfold F
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    simpa only [ν, mul_zero, Real.exp_zero, div_neg, neg_neg, neg_div, one_div] using
      integral_exp_mul_Ioi (neg_neg_of_pos (add_pos hs ht)) (0:ℝ)

