-- Prove2me | solution 2 for SchurWeylQmc.d5_horizontal_merge_general
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:11:20.913115+00:00
-- url     : https://prove2.me/submissions/5c19e125-99e7-4475-9828-7c25b227dafd

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (m t : Int) :
    let a := 2 * m + t
    let c2_mu := m * (m - 1) + m * (m - 3) + t * (t - 5)
    let c2_lam := m * (m - 1) + m * (m - 3) + m * (m - 5) + m * (m - 7) + (2 * t) * (2 * t - 9)
    2 * c2_mu - c2_lam = 2 * (2 * a + t * (2 - t)) := by
  grind
