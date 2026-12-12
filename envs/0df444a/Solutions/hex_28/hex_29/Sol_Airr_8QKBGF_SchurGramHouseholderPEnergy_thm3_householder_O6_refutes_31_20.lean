-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:00:24.438502+00:00
-- url     : https://prove2.me/submissions/9e7c5ace-ae8c-4b09-8822-a270d30a45a1

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution :
    4 * 999 * 1000 + 1 * 4000 = 4000 * 1000 ∧
    4 * 5013989 * (8 - 3) * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1) =
      (5013989 + 1250171) * (
        8 * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1)
        + 4 * 999 * 8 * (8 - 3) * (3 * 1000 + 8 * 1)
        + 1 * 8 * (8 - 3) * (3 * 4000 + 8 * 999)) ∧
    (465835 : Nat) ^ 20 * 5013989 ^ 11 ≤ 1250171 ^ 11 * (10 ^ 6) ^ 20 ∧
    999 ^ 31 * (10 ^ 6) ^ 20 ≤ 116449 ^ 20 * 4000 ^ 31 ∧
    1 ^ 31 * (10 ^ 6) ^ 20 ≤ 23 ^ 20 * 1000 ^ 31 ∧
    4 * 116449 + 23 < 465835 := by
  decide
