-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.unit_exponential_division_calendar_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:58:11.209658+00:00
-- url     : https://prove2.me/submissions/0440b904-7f96-4f68-b010-f22247fcf177

import Mathlib.Probability.Distributions.Exponential

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- A single unit-rate real exponential observation gives every
positive calendar rate by deterministic division. -/
theorem solution (p : ℝ) (hp : 0 < p) :
    (expMeasure 1).map (fun x : ℝ => x / p) = expMeasure p := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  haveI : IsProbabilityMeasure (expMeasure p) := isProbabilityMeasure_expMeasure hp
  have hmeas : Measurable (fun x : ℝ => x / p) := by fun_prop
  haveI : IsProbabilityMeasure ((expMeasure 1).map (fun x : ℝ => x / p)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun y : ℝ => y / p) ⁻¹' Iic x = Iic (p * x) := by
    ext y
    simpa only [mem_preimage, mem_Iic, mul_comm p x] using
      (div_le_iff₀ hp : y / p ≤ x ↔ y ≤ x * p)
  rw [hpre]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (expMeasure 1).real (Iic (p * x)) = (expMeasure p).real (Iic x)
  rw [← cdf_eq_real, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, cdf_expMeasure_eq hp]
  simp only [one_mul, mul_nonneg_iff_of_pos_left hp]
