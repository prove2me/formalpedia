-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.holderSqIntegralV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:07:59.961166+00:00
-- url     : https://prove2.me/submissions/107f8c77-95c7-4cbb-80cc-5479b048fa0b

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter
theorem solution
    {α : Type} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hfm : MemLp f (ENNReal.ofReal 2) μ) (hgm : MemLp g (ENNReal.ofReal 2) μ) :
    (∫ a, f a * g a ∂μ) ^ 2 ≤ (∫ a, (f a) ^ 2 ∂μ) * (∫ a, (g a) ^ 2 ∂μ) := by
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hg) hfm hgm
  simp only [Real.rpow_two] at hH
  have hnn : 0 ≤ ∫ a, f a * g a ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall (fun a => mul_nonneg (hf a) (hg a)))
  have hpow := pow_le_pow_left₀ hnn hH 2
  rw [mul_pow] at hpow
  have e1 : ((∫ a, (f a) ^ 2 ∂μ) ^ ((1 : ℝ) / 2)) ^ 2 = ∫ a, (f a) ^ 2 ∂μ := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt
      (integral_nonneg_of_ae (Filter.Eventually.of_forall (fun a => sq_nonneg (f a))))
  have e2 : ((∫ a, (g a) ^ 2 ∂μ) ^ ((1 : ℝ) / 2)) ^ 2 = ∫ a, (g a) ^ 2 ∂μ := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt
      (integral_nonneg_of_ae (Filter.Eventually.of_forall (fun a => sq_nonneg (g a))))
  rw [e1, e2] at hpow
  exact hpow
