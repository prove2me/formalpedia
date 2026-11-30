-- Prove2me | solution 1 for Kyprianou.Ch06.exponentialClockComplexLaplaceTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:23:56.67197+00:00
-- url     : https://prove2.me/submissions/10db4ae3-af78-4d94-b8bd-c87b27ab6828

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (p : Real) (hp : 0 < p) (z : Complex) (hz : 0 ≤ z.re) :
    (∫ x : Real, Complex.exp (-z * (x : Complex)) ∂expMeasure p) =
      (p : Complex) / ((p : Complex) + z) := by
  change (∫ x : Real, Complex.exp (-z * (x : Complex))
    ∂volume.withDensity (exponentialPDF p)) = _
  have hm : Measurable (exponentialPDF p) :=
    (measurable_exponentialPDFReal p).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hfun : (fun x : Real => (exponentialPDF p x).toReal •
      Complex.exp (-z * (x : Complex))) =
      (Ici (0 : Real)).indicator (fun x => (p : Complex) *
        Complex.exp (-((p : Complex) + z) * (x : Complex))) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal
        (mul_nonneg hp.le (Real.exp_pos _).le), indicator_of_mem (show x ∈ Ici (0 : Real) from hx)]
      rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp,
        mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx), ENNReal.toReal_zero,
        zero_smul, indicator_of_notMem (show x ∉ Ici (0 : Real) from hx)]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]
  rw [integral_exp_mul_complex_Ioi (a := -((p : Complex) + z))
    (by simp; linarith) 0]
  have hn : (p : Complex) + z ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  field_simp [hn]
  simp
