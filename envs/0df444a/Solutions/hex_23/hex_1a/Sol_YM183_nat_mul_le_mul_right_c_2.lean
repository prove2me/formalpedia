-- Prove2me | solution 2 for YM183.nat_mul_le_mul_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:42:56.850208+00:00
-- url     : https://prove2.me/submissions/59eab204-1016-432f-84bc-52260b0dd5f6

import Theorems.hex_23.hex_84.Thm_YM183_nat_add_le_add_c

open YM183

theorem solution (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  induction c with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact nat_add_le_add_c (a * k) (b * k) a b ih h
