-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_prob_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:11:42.575429+00:00
-- url     : https://prove2.me/submissions/8bfba171-a068-47d0-b9bd-1d2cf9d9f35f

import Mathlib

set_option autoImplicit false

theorem solution (a b m : ℕ) (hb : b ≤ a) :
    b.choose (m + 1) * a.choose m ≤ b.choose m * a.choose (m + 1) := by
  have hb' := Nat.choose_succ_right_eq b m
  have ha' := Nat.choose_succ_right_eq a m
  have key : b.choose (m + 1) * a.choose m * (m + 1) ≤ b.choose m * a.choose (m + 1) * (m + 1) := by
    calc b.choose (m + 1) * a.choose m * (m + 1)
        = b.choose (m + 1) * (m + 1) * a.choose m := by ring
      _ = b.choose m * (b - m) * a.choose m := by rw [hb']
      _ ≤ b.choose m * (a - m) * a.choose m := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
      _ = b.choose m * (a.choose m * (a - m)) := by ring
      _ = b.choose m * (a.choose (m + 1) * (m + 1)) := by rw [ha']
      _ = b.choose m * a.choose (m + 1) * (m + 1) := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos m)
