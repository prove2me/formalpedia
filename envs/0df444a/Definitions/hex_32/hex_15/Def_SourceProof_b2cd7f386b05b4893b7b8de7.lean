-- Prove2me | Definitions.hex_32.hex_15.Def_SourceProof_b2cd7f386b05b4893b7b8de7
-- name    : SourceProof_b2cd7f386b05b4893b7b8de7
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:44:03.54635+00:00
-- url     : https://prove2.me/theorems/3215c1ba-418a-5c68-a0a7-8e453f1c9d92
-- title:
--   Source proof: rpow lintegral le
-- statement:
--   This module preserves the source proof of rpow lintegral le in the Mean Inequalities development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/MeanInequalities.lean#L10-L20

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities


@[expose] public section

open MeasureTheory ENNReal

theorem _root_.Prove2MeSourceProof.h_b2cd7f386b05b4893b7b8de7 {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, f x ∂μ) ^ r ≤ (μ Set.univ) ^ (r - 1) * ∫⁻ x, (f x) ^ r ∂μ := calc
  (∫⁻ x, f x ∂μ) ^ r
    = (eLpNorm' f 1 μ) ^ r := by simp [eLpNorm']
  _ ≤ (μ Set.univ) ^ (r - 1) * ∫⁻ x, (f x) ^ r ∂μ := by
    grw [mul_comm, eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (by simp) hr hf.aestronglyMeasurable,
      mul_rpow_of_nonneg _ _ (by linarith), ← rpow_mul, eLpNorm', one_div,
      rpow_inv_rpow (by linarith)]
    field_simp
    simp
namespace ENNReal

end ENNReal


