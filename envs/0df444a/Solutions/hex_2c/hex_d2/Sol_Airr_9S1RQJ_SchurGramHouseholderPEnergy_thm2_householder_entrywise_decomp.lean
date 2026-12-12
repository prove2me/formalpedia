-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:01:21.830661+00:00
-- url     : https://prove2.me/submissions/f12fcd58-6b7f-4fc9-ad58-7388eace4b9e

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (p : Int) :
    (1 - 2 * p) * (1 - 2 * p) = (1 - 4 * p) + 4 * p * p := by
  have h2 : 2 * p * (2 * p) = 4 * (p * p) := by
    have : (2 : Int) * 2 = 4 := rfl
    rw [← this]; ac_rfl
  have h4 : 4 * p * p = 4 * (p * p) := Int.mul_assoc 4 p p
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h2, h4]
  omega
