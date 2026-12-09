-- Prove2me | solution 1 for RecoverabilityGeometryV2.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:46:58.246536+00:00
-- url     : https://prove2.me/submissions/3f056324-129e-4c1f-bfdb-e616464a3763

import Definitions.hex_62.hex_63.Def_RecoverabilityGeometryV2_9A1BWQ

open RecoverabilityGeometryV2

theorem solution (x : Int) : 0 <= x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h2 : 0 <= -x := by omega
    have h3 : 0 <= (-x) * (-x) := Int.mul_nonneg h2 h2
    rw [Int.neg_mul_neg] at h3
    exact h3
