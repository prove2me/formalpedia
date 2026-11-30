-- Prove2me | solution 1 for Auto.aux_mainTwisted_high_dyadic_ENNReal_product
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:47:51.117128+00:00
-- url     : https://prove2.me/submissions/bda71bca-924c-4eb6-b1ea-4a926c690643

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(C : ℝ) (q : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ q) *
      ENNReal.ofReal (C * (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ))) =
      ENNReal.ofReal ((C / 4) * (1 / 2 : ℝ) ^ q) := by
  have h4 : (2 : ℝ) ^ (-2 * ((q + 1 : ℕ) : ℤ)) = 1 / (4 * (2 ^ q * 2 ^ q)) := by
    rw [show -2 * ((q + 1 : ℕ) : ℤ) = -((2 * (q + 1) : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [show 2 * (q + 1) = q + q + 2 by ring, pow_add, pow_add]
    norm_num; ring
  rw [← ENNReal.ofReal_mul (by positivity), h4]
  congr 1
  field_simp
  rw [mul_comm ((2:ℝ) ^ q) C, mul_assoc, ← mul_pow]; norm_num
