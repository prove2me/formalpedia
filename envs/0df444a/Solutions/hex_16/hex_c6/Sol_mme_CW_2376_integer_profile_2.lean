-- Prove2me | solution 2 for mme_CW_2376_integer_profile
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:14:03.692576+00:00
-- url     : https://prove2.me/submissions/72be668a-29a4-4bbd-96c6-ca9d1005f7b1

import Mathlib.Tactic
theorem solution (m : ℕ) :
    3 * (699 * m) + 6 * (37518 * m) +
        3 * (307638 * m) + 3 * (616627 * m) = 3000000 * m ∧
    2 * (699 * m) + 2 * (37518 * m) + 307638 * m = 384072 * m ∧
    2 * (37518 * m) + 2 * (616627 * m) = 1308290 * m ∧
    2 * (307638 * m) + 616627 * m = 1231903 * m ∧
    2 * (37518 * m) = 75036 * m ∧
    699 * m = 699 * m ∧
    384072 * m + 1308290 * m + 1231903 * m +
        75036 * m + 699 * m = 3000000 * m := by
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
