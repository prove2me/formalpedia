-- Prove2me | solution 4 for AvramDividend.Classical.paymentTimes_lintegral_smul_volume
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:49.267841+00:00
-- url     : https://prove2.me/submissions/c31c8f6d-8f27-42e3-91b6-9ebe089d42e9

import Theorems.hex_88.hex_da.Thm_AvramDividend_Classical_paymentTimes_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open AvramDividend.Classical MeasureTheory Set
open scoped NNReal ENNReal
theorem solution
    (σ : ℝ≥0∞) (c : ℝ≥0∞) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ t in paymentTimes σ, w t ∂(c • volume)) =
    (∫⁻ t in paymentTimes σ, c * w t ∂volume) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold paymentTimes; try unfold volume; first | fun_prop | continuity | measurability | simp_all | aesop)
