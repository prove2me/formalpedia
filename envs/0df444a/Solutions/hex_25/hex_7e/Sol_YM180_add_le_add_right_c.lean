-- Prove2me | solution 1 for YM180.add_le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:40:02.615579+00:00
-- url     : https://prove2.me/submissions/e8ef7bd4-9d22-4eb1-902a-d8e007c038bf

import Theorems.hex_30.hex_96.Thm_YM180_add_le_add_left_c

open YM180

theorem solution {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c := by
  rw [Nat.add_comm a c, Nat.add_comm b c]
  exact add_le_add_left_c h c
