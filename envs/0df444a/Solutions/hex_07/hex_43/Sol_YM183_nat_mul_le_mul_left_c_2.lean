-- Prove2me | solution 2 for YM183.nat_mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:43:13.730935+00:00
-- url     : https://prove2.me/submissions/7c57f30b-3a29-48ee-af0f-8c759655d020

import Theorems.hex_23.hex_1a.Thm_YM183_nat_mul_le_mul_right_c

open YM183

theorem solution (c a b : Nat) (h : a ≤ b) : c * a ≤ c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact nat_mul_le_mul_right_c a b c h
