-- Prove2me | solution 2 for mme_CW_square_profile_marginal_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:24.656497+00:00
-- url     : https://prove2.me/submissions/b7fee3bb-5028-4f0b-9555-a657710d3b55

import Mathlib.Tactic
theorem solution
    (A B C D N : ℕ)
    (hnorm : 3 * A + 6 * B + 3 * C + 3 * D = N) :
    (2 * A + 2 * B + C) + (2 * B + 2 * D) +
        (2 * C + D) + 2 * B + A = N := by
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
