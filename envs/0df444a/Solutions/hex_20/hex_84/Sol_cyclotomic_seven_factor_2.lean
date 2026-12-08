-- Prove2me | solution 2 for cyclotomic_seven_factor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:07.795463+00:00
-- url     : https://prove2.me/submissions/0c77c2fe-e576-42a6-82f3-d28dc4d15a9b

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
theorem solution (a b : ℤ) : a ^ 7 + b ^ 7 = (a + b) * (a ^ 6 - a ^ 5 * b + a ^ 4 * b ^ 2 - a ^ 3 * b ^ 3 + a ^ 2 * b ^ 4 - a * b ^ 5 + b ^ 6) := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
