-- Prove2me | solution 2 for AvramDividend.Classical.bv_positive_interval_restricted_volume_ne_zero_ws01c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:52.384524+00:00
-- url     : https://prove2.me/submissions/941d9b9d-1c99-45a9-9b65-da37e4359aca

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal
theorem solution :
    (volume.restrict (Ioc (0 : ℝ) 1) : Measure ℝ) ≠ 0 := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
