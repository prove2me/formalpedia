-- Prove2me | solution 1 for YM180.mul_lt_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:40:35.715051+00:00
-- url     : https://prove2.me/submissions/5473843d-d412-452d-95cc-d9c2cada2419

import Theorems.hex_30.hex_05.Thm_YM180_add_lt_add_left_c
import Theorems.hex_48.hex_37.Thm_YM180_add_lt_add_right_c

open YM180

theorem solution {c a b : Nat} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  cases c with
  | zero => cases hc
  | succ k =>
    induction k with
    | zero =>
      rw [Nat.one_mul, Nat.one_mul]
      exact h
    | succ m ih =>
      rw [Nat.succ_mul (m + 1) a, Nat.succ_mul (m + 1) b]
      exact Nat.lt_trans (add_lt_add_right_c (ih (Nat.zero_lt_succ m)) a) (add_lt_add_left_c h ((m + 1) * b))
