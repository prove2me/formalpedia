-- Prove2me | solution 1 for YM183.nat_mul_le_mul_left_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:41:47.795284+00:00
-- url     : https://prove2.me/submissions/dd31f088-e7de-4e43-a8b3-8146111604b1

theorem solution (c a b : Nat) (h : a ≤ b) : c * a ≤ c * b := by
  exact Nat.mul_le_mul_left c h
