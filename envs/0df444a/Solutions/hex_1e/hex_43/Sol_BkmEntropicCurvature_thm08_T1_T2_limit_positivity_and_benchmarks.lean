-- Prove2me | solution 1 for BkmEntropicCurvature.thm08_T1_T2_limit_positivity_and_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:17:41.429859+00:00
-- url     : https://prove2.me/submissions/bba7c8de-0b9b-426d-a474-e3f7c75a696a

import Mathlib.Tactic
theorem solution (gd gu : Int) (hgd : gd > 0) (hgu : gu >= 0) :
    (2 * (gd + gu) * (gd + gu) + 4 * gd * gu >= 2 * gd * gd) /\
    (2 * (1 + 0) * (1 + 0) + 4 * 1 * 0 = (2 : Int)) /\
    (3 * (1 + 0) = (3 : Int)) /\
    (2 * (5 + 1) * (5 + 1) + 4 * 5 * 1 = (92 : Int)) /\
    (3 * (5 + 1) * 5 = (90 : Int)) := by
  refine ⟨by nlinarith [mul_nonneg hgd.le hgu, mul_nonneg hgu hgu], by norm_num, by norm_num, by norm_num, by norm_num⟩
