-- Prove2me | solution 1 for MathlibGap.gaussianReal_withDensity_exp_eq_gaussianReal
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-05T20:25:21.414729+00:00
-- url     : https://prove2.me/submissions/e28292c5-8dc3-4304-97a8-6032d2a81dbd

import Mathlib

open MeasureTheory ProbabilityTheory

theorem solution (m : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).withDensity
        (fun t => ENNReal.ofReal (Real.exp (t * m - m ^ 2 / 2))) =
      ProbabilityTheory.gaussianReal m 1 := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring
