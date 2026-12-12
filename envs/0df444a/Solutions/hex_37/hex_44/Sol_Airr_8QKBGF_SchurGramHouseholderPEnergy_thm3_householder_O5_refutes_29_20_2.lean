-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O5_refutes_29_20
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:00:07.280544+00:00
-- url     : https://prove2.me/submissions/8c097737-1537-47ac-b940-45c54734d04c

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution :
    3 * 333 * 1000 + 1 * 1000 = 1000 * 1000 ∧
    4 * 12038967 * (3 - 1) * (1 * 1000 + 3 * 333) * (1 * 1000 + 3 * 1) =
      (12038967 + 4001009) * (
        3 * (1 * 1000 + 3 * 333) * (1 * 1000 + 3 * 1)
        + 3 * 333 * 3 * (3 - 1) * (1 * 1000 + 3 * 1)
        + 1 * 3 * (3 - 1) * (1 * 1000 + 3 * 333)) ∧
    (609131 : Nat) ^ 20 * 12038967 ^ 9 ≤ 4001009 ^ 9 * (10 ^ 6) ^ 20 ∧
    333 ^ 29 * (10 ^ 6) ^ 20 ≤ 203023 ^ 20 * 1000 ^ 29 ∧
    1 ^ 29 * (10 ^ 6) ^ 20 ≤ 45 ^ 20 * 1000 ^ 29 ∧
    3 * 203023 + 45 < 609131 := by
  decide
