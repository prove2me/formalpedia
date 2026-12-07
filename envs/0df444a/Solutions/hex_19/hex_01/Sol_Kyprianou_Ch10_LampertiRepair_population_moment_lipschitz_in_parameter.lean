-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.population_moment_lipschitz_in_parameter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:49:44.677803+00:00
-- url     : https://prove2.me/submissions/64e2c84d-ad0b-4276-b53b-3dfbc7981513

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem uniformDampedMomentDifference (d a b x : ℝ)
    (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) (hx : 0 ≤ x) :
    ‖x * Real.exp (-(b*x)) - x * Real.exp (-(a*x))‖ ≤ ((d/2)⁻¹)^2 * ‖b-a‖ := by
  let f (z : ℝ) := x * Real.exp (-(z*x))
  have hDeriv (z : ℝ) : HasDerivAt f (x * (Real.exp (-(z*x)) * (-x))) z := by
    simpa [f] using (((hasDerivAt_id z).mul_const x).neg.exp.const_mul x)
  have hc : 0 < d/2 := by linarith
  have he (z : ℝ) (hz : d ≤ z) : ‖deriv f z‖ ≤ ((d/2)⁻¹)^2 := by
    rw [(hDeriv z).deriv]
    have hxe : 0 ≤ x * Real.exp (-((d/2)*x)) :=
      mul_nonneg hx (Real.exp_nonneg _)
    have hbound : x * Real.exp (-((d/2)*x)) ≤ (d/2)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hc]
      rw [show x * Real.exp (-((d/2)*x)) * (d/2) =
        ((d/2)*x) * Real.exp (-((d/2)*x)) by ring]
      exact (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
    have hmono : Real.exp (-(z*x)) ≤ Real.exp (-(d*x)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_right hz hx)
    have hsq : (x * Real.exp (-((d/2)*x)))^2 ≤ ((d/2)⁻¹)^2 :=
      pow_le_pow_left₀ hxe hbound _
    have hexp : Real.exp (-(d*x)) = Real.exp (-((d/2)*x))^2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1 <;> ring
    calc
      ‖x * (Real.exp (-(z*x)) * (-x))‖ = x^2 * Real.exp (-(z*x)) := by
        simp only [norm_mul, norm_neg, Real.norm_of_nonneg hx,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        ring
      _ ≤ x^2 * Real.exp (-(d*x)) := mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      _ = (x * Real.exp (-((d/2)*x)))^2 := by rw [hexp]; ring
      _ ≤ _ := hsq
  exact (convex_Ici d).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hDeriv z).differentiableAt) (fun z hz => he z hz) ha hb

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hz : Measurable Z) (d a b : ℝ) (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) :
    let M (q : ℝ) := ∫ w, (Z w).toReal * Real.exp (-(q*(Z w).toReal)) ∂P
    ‖M b-M a‖ ≤ ((d/2)⁻¹)^2 * ‖b-a‖ := by
  let G (q : ℝ) (w : Ω) : ℝ := (Z w).toReal * Real.exp (-(q*(Z w).toReal))
  have hi (q : ℝ) (hq : 0 < q) : Integrable (G q) P := by
    have H := hz.ennreal_toReal
    have hMeas : Measurable (G q) := H.mul ((H.const_mul q).neg.exp)
    apply Integrable.of_bound hMeas.aestronglyMeasurable q⁻¹
    filter_upwards with w
    let x := (Z w).toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    change ‖x*Real.exp (-(q*x))‖ ≤ q⁻¹
    rw [Real.norm_of_nonneg (mul_nonneg hx (Real.exp_nonneg _)),inv_eq_one_div]
    apply (le_div_iff₀ hq).mpr
    rw [show x * Real.exp (-(q*x))*q = (q*x)*Real.exp (-(q*x)) by ring]
    exact (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  change ‖(∫ w, G b w ∂P)-(∫ w, G a w ∂P)‖ ≤ _
  rw [← integral_sub (hi b (hd.trans_le hb)) (hi a (hd.trans_le ha))]
  have H := norm_integral_le_of_norm_le_const
    (μ := P) (f := fun w => G b w-G a w) (C := ((d/2)⁻¹)^2 * ‖b-a‖)
    (Eventually.of_forall (fun w => uniformDampedMomentDifference d a b (Z w).toReal hd ha hb ENNReal.toReal_nonneg))
  simpa using H
