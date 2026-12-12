-- Prove2me | solution 2 for IndepPolyCollapseCore.coclique_kbar2_parity_split_all_m
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:10:34.11455+00:00
-- url     : https://prove2.me/submissions/9c9e7463-dd80-4b2a-8f2c-a4bb87992c17

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X
import Theorems.hex_cc.hex_71.Thm_IndepPolyCollapseCore_two_pow_beats_quad_10

open IndepPolyCollapseCore

theorem solution (m : Nat) (hm : 10 ≤ m) :
    6 * ((m + 1) * (3 * m + 4)) < 3 * (2 ^ m + m) := by
  have h := two_pow_beats_quad_10 m hm
  have h6 : 6 * ((m + 1) * (3 * m + 4)) = 3 * (2 * ((m + 1) * (3 * m + 4))) := by
    rw [← Nat.mul_assoc 3 2 ((m + 1) * (3 * m + 4))]
  rw [h6]
  omega
