-- Prove2me | solution 2 for C89cBilinearRefinement.thm_universal_c4_counts_m3456
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:34:44.006647+00:00
-- url     : https://prove2.me/submissions/a2de5310-0d8b-4d0d-ab63-18e4dbd9415d

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    (3 * 2 ^ (3 * 3 - 5) = 48 ∧ (2 ^ (3 - 2) - 1) ^ 2 * 2 ^ (3 - 1) = 4) ∧
    (3 * 2 ^ (3 * 4 - 5) = 384 ∧ (2 ^ (4 - 2) - 1) ^ 2 * 2 ^ (4 - 1) = 72) ∧
    (3 * 2 ^ (3 * 5 - 5) = 3072 ∧ (2 ^ (5 - 2) - 1) ^ 2 * 2 ^ (5 - 1) = 784) ∧
    (3 * 2 ^ (3 * 6 - 5) = 24576 ∧ (2 ^ (6 - 2) - 1) ^ 2 * 2 ^ (6 - 1) = 7200) := by
  decide
