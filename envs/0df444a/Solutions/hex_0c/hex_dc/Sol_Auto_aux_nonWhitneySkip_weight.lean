-- Prove2me | solution 1 for Auto.aux_nonWhitneySkip_weight
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:52:37.756337+00:00
-- url     : https://prove2.me/submissions/ca2afb67-0dbf-406a-b472-87398d643dcf

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J) :
    min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) =
      Real.rpow 2 (1 - Real.rpow 2 (2 - (n : ℝ))) *
        min 1 (Real.rpow ((2 * J : ℕ) : ℝ)
          (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) := by
  set e : ℝ := -1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1) with he_def
  have hz : (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1) = (2 : ℝ) ^ (2 - (n : ℝ)) := by
    rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  have he : e ≤ 0 := by
    have : (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    rw [he_def]; linarith
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h1 : (J : ℝ) ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 he
  have h2 : ((2 * J : ℕ) : ℝ) ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by push_cast; linarith) he
  show min 1 ((J : ℝ) ^ e) = (2 : ℝ) ^ (1 - (2 : ℝ) ^ (2 - (n : ℝ))) * min 1 (((2 * J : ℕ) : ℝ) ^ e)
  rw [min_eq_right h1, min_eq_right h2]
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num)]
  rw [show 1 - (2 : ℝ) ^ (2 - (n : ℝ)) + e = 0 by rw [he_def, hz]; ring, Real.rpow_zero, one_mul]
