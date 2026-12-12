-- Prove2me | solution 1 for C89cBilinearRefinement.thm_universal_c4_counts_m3456
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:31:06.561536+00:00
-- url     : https://prove2.me/submissions/ea95faf8-2629-444f-953f-bbcabe7f5ee4

import Mathlib
theorem solution :
    (3 * 2 ^ (3 * 3 - 5) = 48 ∧ (2 ^ (3 - 2) - 1) ^ 2 * 2 ^ (3 - 1) = 4) ∧
    (3 * 2 ^ (3 * 4 - 5) = 384 ∧ (2 ^ (4 - 2) - 1) ^ 2 * 2 ^ (4 - 1) = 72) ∧
    (3 * 2 ^ (3 * 5 - 5) = 3072 ∧ (2 ^ (5 - 2) - 1) ^ 2 * 2 ^ (5 - 1) = 784) ∧
    (3 * 2 ^ (3 * 6 - 5) = 24576 ∧ (2 ^ (6 - 2) - 1) ^ 2 * 2 ^ (6 - 1) = 7200) := by norm_num
