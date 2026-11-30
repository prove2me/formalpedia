-- Prove2me | solution 1 for Kyprianou.Ch06.poissonCountPrefixSurvivalWeights
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:33:31.74713+00:00
-- url     : https://prove2.me/submissions/2bcfa384-6e03-41aa-9201-558adf8256b5

import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem solution
    (rho lambda : Real) (hrho : 0 < rho ∧ rho ≤ 1) (hlambda : 0 < lambda)
    (k : Nat) (dt : Fin k → NNReal) (n : Fin k → Nat) :
    (∏ i : Fin k, poissonMeasure
      (ENNReal.ofReal (lambda * rho * (dt i : Real))).toNNReal {n i}) *
      ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * ∑ i : Fin k, (dt i : Real))) =
    (∏ i : Fin k, poissonMeasure
      (ENNReal.ofReal (lambda * (dt i : Real))).toNNReal {n i}) *
      ENNReal.ofReal (rho ^ (∑ i : Fin k, n i)) := by
  have hweight : ∀ t : Real, 0 ≤ t → ∀ j : Nat,
      poissonMeasure (ENNReal.ofReal (lambda * rho * t)).toNNReal {j} *
        ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * t)) =
      poissonMeasure (ENNReal.ofReal (lambda * t)).toNNReal {j} *
        ENNReal.ofReal (rho ^ j) := by
    intro t ht j
    have h1 : 0 ≤ lambda * rho * t := mul_nonneg (mul_nonneg hlambda.le hrho.1.le) ht
    have h2 : 0 ≤ lambda * t := by positivity
    rw [poissonMeasure_singleton, poissonMeasure_singleton]
    simp only [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal h1,
      ENNReal.toReal_ofReal h2]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show lambda * rho * t = lambda * t * rho by ring, mul_pow]
    rw [show -(lambda * (1-rho)) * t = -(lambda*t) - -(lambda*t*rho) by ring]
    rw [Real.exp_sub]
    field_simp [Real.exp_ne_zero]
  have he : ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) *
      ∑ i : Fin k, (dt i : Real))) =
      ∏ i : Fin k, ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * (dt i : Real))) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => (Real.exp_pos _).le
  have hg : ENNReal.ofReal (rho ^ (∑ i : Fin k, n i)) =
      ∏ i : Fin k, ENNReal.ofReal (rho ^ n i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => pow_nonneg hrho.1.le _
  rw [he, hg, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact hweight (dt i : Real) (dt i).2 (n i)
