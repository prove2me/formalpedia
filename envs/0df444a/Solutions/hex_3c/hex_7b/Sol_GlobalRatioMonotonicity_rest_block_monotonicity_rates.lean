-- Prove2me | solution 1 for GlobalRatioMonotonicity.rest_block_monotonicity_rates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:30:45.762757+00:00
-- url     : https://prove2.me/submissions/0d4560d1-29bc-4fc5-b365-810d85de38e3

import Mathlib

theorem solution :
    let beta0 : Rat := 1000 / 9
    let c0 : Rat := 7 / 10
    let v0 : Rat := 159 / 500
    c0 * c0 < 1 / 2 ∧
    (11 / 2 : Rat) / beta0 < 2 * c0 * v0 ∧
    (1 / 10 : Rat) < 1 / 9 ∧
    (7 : Rat) / beta0 < (8 / 3 : Rat) * c0 := by
  intro beta0 c0 v0
  simp only [beta0, c0, v0]
  norm_num
