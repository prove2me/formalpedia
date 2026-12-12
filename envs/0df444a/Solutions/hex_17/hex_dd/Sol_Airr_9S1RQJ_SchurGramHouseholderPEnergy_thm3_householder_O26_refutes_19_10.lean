-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O26_refutes_19_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:04:31.799934+00:00
-- url     : https://prove2.me/submissions/ffbeb557-d027-41d5-b110-4c303ec6327a

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution :
    24 * 3333 * 10000 + 1 * 80000 = 80000 * 10000 ∧
    4 * 24648008283 * (48 - 23) * (23 * 80000 + 48 * 3333) * (23 * 10000 + 48 * 1) =
      (24648008283 + 1026786317) * (
        48 * (23 * 80000 + 48 * 3333) * (23 * 10000 + 48 * 1)
        + 24 * 3333 * 48 * (48 - 23) * (23 * 10000 + 48 * 1)
        + 1 * 48 * (48 - 23) * (23 * 80000 + 48 * 3333)) ∧
    (57243794 : Nat) ^ 10 * 24648008283 ^ 9 ≤ 1026786317 ^ 9 * (10 ^ 9) ^ 10 ∧
    3333 ^ 19 * (10 ^ 9) ^ 10 ≤ 2385153 ^ 10 * 80000 ^ 19 ∧
    1 ^ 19 * (10 ^ 9) ^ 10 ≤ 26 ^ 10 * 10000 ^ 19 ∧
    24 * 2385153 + 26 < 57243794 := by
  decide
