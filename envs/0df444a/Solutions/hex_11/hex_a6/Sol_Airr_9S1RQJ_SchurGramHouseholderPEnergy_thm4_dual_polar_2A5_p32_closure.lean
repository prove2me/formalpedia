-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_p32_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:05:11.437691+00:00
-- url     : https://prove2.me/submissions/16e61daf-552a-407d-b50a-3514af659a58

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution :
    53 ^ 2 < 22 ^ 2 * 6 ∧
    32 ^ 2 < 5 ^ 2 * 42 ∧
    81 < 53 + 32 ∧
    44 ^ 2 * 3 < 77 ^ 2 ∧
    9 ^ 2 * 21 < 42 ^ 2 ∧
    77 + 42 < 229 ∧
    229 ^ 2 < 162 ^ 2 * 2 ∧
    1 * 42 + 252 * 9 = 616 * 3 + 22 * 21 ∧
    1 + 252 + 616 + 22 = 891 ∧
    1 * 42 ^ 2 + 252 * 9 ^ 2 + 616 * 3 ^ 2 + 22 * 21 ^ 2 = 891 * 42 := by
  decide
