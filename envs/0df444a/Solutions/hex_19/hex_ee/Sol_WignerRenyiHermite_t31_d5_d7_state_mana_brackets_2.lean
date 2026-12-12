-- Prove2me | solution 2 for WignerRenyiHermite.t31_d5_d7_state_mana_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:32:04.28177+00:00
-- url     : https://prove2.me/submissions/cf95b2a1-daaf-4fab-b31a-ff87a5f28ad1

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution :
    (24494897 : Int) * 24494897 < 6 * 10000000 * 10000000 ∧
    6 * 10000000 * 10000000 < (24494898 : Int) * 24494898 ∧
    5 * 21595910 < 10000000 + 4 * 24494897 ∧
    10000000 + 4 * 24494898 < 5 * 21595920 ∧
    (14142135 : Int) * 14142135 < 2 * 10000000 * 10000000 ∧
    2 * 10000000 * 10000000 < (14142136 : Int) * 14142136 ∧
    7 * 25672230 < 10000000 + 12 * 14142135 ∧
    10000000 + 12 * 14142136 < 7 * 25672240 := by
  decide
