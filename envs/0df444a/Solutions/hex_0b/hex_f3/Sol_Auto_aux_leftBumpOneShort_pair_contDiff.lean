-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_pair_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:45:51.366248+00:00
-- url     : https://prove2.me/submissions/044bec5d-1511-4100-8b19-77f1804ac19f

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(q : ℝ → ℂ) (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 2 (fun z : ℝ => q z * q (-z)) := by
  exact hq.mul (hq.comp contDiff_neg)
