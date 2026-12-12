-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_dir1_refutes_11_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:04:59.91082+00:00
-- url     : https://prove2.me/submissions/dcaa02b6-41b0-4840-b942-0db40397a970

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution :
    (610343 : Nat) ^ 10 ≤ 42 ^ 11 * 10000 ^ 10 ∧
    (112115 : Nat) ^ 10 ≤ 9 ^ 11 * 10000 ^ 10 ∧
    2 * 3 ^ 11 * 10000 ^ 10 ≤ 35887 ^ 10 ∧
    2 * 21 ^ 11 * 10000 ^ 10 ≤ 305172 ^ 10 ∧
    616 * 35887 + 22 * 305172 < 1 * 610343 + 252 * 112115 := by
  decide
