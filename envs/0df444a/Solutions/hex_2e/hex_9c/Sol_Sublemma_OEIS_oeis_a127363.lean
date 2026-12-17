-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a127363
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:57.957666+00:00
-- url     : https://prove2.me/submissions/caebbe24-3995-4a4d-abb8-6866cdc60a36

import Mathlib
import Definitions.hex_2c.hex_82.Def_Sublemma_Rem_oeis_a127363

set_option autoImplicit false

open Problem

namespace Problem
open Finset

noncomputable def R (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => 16 * (R n m + n.choose m)

lemma RP (n m : ℕ) : R (n + 1) (m + 1) = 17 * R n m + 16 * n.choose m := by
  induction m with
  | zero => simp [R]
  | succ m ih => rw [R, ih, R, Nat.choose_succ_succ']; push_cast; ring

lemma P (n M : ℕ) : ∑ k ∈ range (2 * M), (n.choose (k / 2) : ℚ) * (-1 / 4) ^ k = 3 / 4 * R n M / 16 ^ M := by
  induction M with
  | zero => simp [R]
  | succ M ih =>
    rw [mul_add_one, sum_range_succ, sum_range_succ, ih, R, show (2 * M + 1) / 2 = M by omega,
      Nat.mul_div_cancel_left _ two_pos, pow_succ, pow_mul]
    norm_num [div_pow]
    field_simp
    ring

lemma aq (n : ℕ) : (a n : ℚ) = (-4) ^ n * ∑ k ∈ range (n + 1), (n.choose (k / 2) : ℚ) * (-1 / 4) ^ k := by
  simp only [a, mul_sum]; push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [pow_sub₀ _ (by norm_num) (by simpa [Nat.lt_succ_iff] using hk), div_eq_mul_inv, ← inv_pow]
  ring

lemma aO (m : ℕ) : (a (2 * m + 1) : ℚ) = -3 / 16 * (17 * R (2 * m) m + 16 * (2 * m).choose m) := by
  rw [aq, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, P, RP, pow_succ, pow_mul]
  field_simp
  ring

lemma aE (m : ℕ) : (a (2 * m) : ℚ) = 3 / 4 * R (2 * m) m + (2 * m).choose m := by
  rw [aq, sum_range_succ, P, Nat.mul_div_cancel_left _ two_pos, pow_mul, pow_mul]
  norm_num [div_pow]
  field_simp

lemma cq (m : ℕ) : ((2 * m + 1).choose m : ℚ) = (2 * m + 1) / (m + 1) * (2 * m).choose m := by
  have : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose m * (m + 1) := by
    rw [Nat.add_one_mul_choose_eq, Nat.choose_symm_half]
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exact_mod_cast this.symm

lemma rq (m : ℕ) : R (2 * (m + 1)) (m + 1) = 289 / 16 * R (2 * m) m + 17 * (2 * m).choose m - (2 * m + 1).choose m := by
  have h := RP (2 * m) m
  rw [R] at h
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, RP]
  linear_combination 17 / 16 * h

lemma tq (m : ℕ) : ((2 * (m + 1)).choose (m + 1) : ℚ) = 2 * (2 * m + 1) / (m + 1) * (2 * m).choose m := by
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
  push_cast; rw [cq]; ring

end Problem

theorem solution : ∀ n : ℕ, 3 ≤ n →
    4 * n * a n + (17 * n - 8 : ℤ) * a (n - 1) + (2 * (-8 * n - 1) : ℤ) * a (n - 2) +
      (68 * (-n + 2 : ℤ)) * a (n - 3) = 0 := by
  open Problem in
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
  qify
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * m + 3 = 2 * (m + 1) + 1 by ring, show 2 * m + 2 = 2 * (m + 1) by ring, aO, aO, aE, aE, rq, tq, cq]
    push_cast
    field_simp
    ring
  · rw [show 2 * m + 1 + 3 = 2 * (m + 1 + 1) by ring, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, aO, aO, aE, aE]
    simp only [rq, tq, cq]
    push_cast
    field_simp
    ring
