-- Prove2me | Definitions.hex_26.hex_ac.Def_SpectralLaplaceCore_Defs
-- name    : SpectralLaplaceCore_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:49:03.7993+00:00
-- url     : https://prove2.me/theorems/26acf3f5-fab4-53d5-81cf-b95d58a89e09
-- title:
--   Laplace spectral-measure core
-- statement:
--   Finite scalar Laplace transforms, support lemmas, integrability, nonnegativity, and interval envelopes.
-- source:
--   Direct development, results/yang-mills-spectral/ScalarLaplace.lean (source SHA-256 9cc336934947a93275c1aea3df0b78775dc24c8b3bc4b2ee21ac30bdffc9eba3), with semantic checks and an inhabited singleton PVM instance.

import Mathlib

namespace YangMills.SpectralAudit

open Filter Topology Set MeasureTheory

/-- The Laplace diagonal of a real finite spectral measure, as a real-valued
Bochner integral. -/
noncomputable def diagonalLaplace (ν : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, Real.exp (-t * x) ∂ν

/-- A null open lower ray gives an almost-everywhere lower endpoint. -/
theorem ae_ge_of_measure_Iio_zero {ν : Measure ℝ} {a : ℝ}
    (hν : ν (Iio a) = 0) : ∀ᵐ x ∂ν, a ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ a ≤ x} = Iio a := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_Iio, not_le]
  rw [hset]
  exact hν

/-- Support away from negative energies in almost-everywhere form. -/
theorem ae_nonneg_of_measure_Iio_zero {ν : Measure ℝ}
    (hν : ν (Iio 0) = 0) : ∀ᵐ x ∂ν, 0 ≤ x :=
  ae_ge_of_measure_Iio_zero hν

/-- For nonnegative spectral support and nonnegative physical time, the
Laplace kernel is integrable. No boundedness of the support is needed. -/
theorem integrable_exp_neg_mul {ν : Measure ℝ} [IsFiniteMeasure ν]
    {t : ℝ} (ht : 0 ≤ t) (hν : ν (Iio 0) = 0) :
    Integrable (fun x : ℝ => Real.exp (-t * x)) ν := by
  apply Integrable.of_bound
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1
  filter_upwards [ae_nonneg_of_measure_Iio_zero hν] with x hx
  change |Real.exp (-t * x)| ≤ 1
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx)

/-- Laplace diagonals are nonnegative, including the zero-measure case. -/
theorem diagonalLaplace_nonneg (ν : Measure ℝ) (t : ℝ) :
    0 ≤ diagonalLaplace ν t := by
  exact integral_nonneg (fun x => Real.exp_nonneg (-t * x))

/-- Restriction to `[a,b]` gives the exponential lower envelope used in the
sequential dense-diagonal criterion. The coefficient is the real mass of the
interval; finiteness rules out the `ENNReal.toReal` infinity pitfall. -/
theorem diagonalLaplace_Icc_lower {ν : Measure ℝ} [IsFiniteMeasure ν]
    {t b : ℝ} (ht : 0 ≤ t) (hν : ν (Iio 0) = 0) (a : ℝ) :
    (ν (Icc a b)).toReal * Real.exp (-t * b) ≤ diagonalLaplace ν t := by
  have hint : Integrable (fun x : ℝ => Real.exp (-t * x)) ν :=
    integrable_exp_neg_mul ht hν
  calc
    (ν (Icc a b)).toReal * Real.exp (-t * b) =
        ∫ _x : ℝ in Icc a b, Real.exp (-t * b) ∂ν := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    _ ≤ ∫ x : ℝ in Icc a b, Real.exp (-t * x) ∂ν := by
      apply setIntegral_mono_on (integrable_const _) hint.integrableOn measurableSet_Icc
      intro x hx
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hx.2 (neg_nonpos.mpr ht)
    _ ≤ diagonalLaplace ν t := by
      exact setIntegral_le_integral hint
        (Eventually.of_forall (fun x => Real.exp_nonneg (-t * x)))
















end YangMills.SpectralAudit


