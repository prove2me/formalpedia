-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm22_c4_strictly_beats_star_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:00:43.729771+00:00
-- url     : https://prove2.me/submissions/112e7b95-befc-4dd9-8847-ce124ce21e61

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution :
    (2 : Int) * 3 > 4 ∧ 2 * 3 = 3 * 2 ∧ 4 * 3 = 2 * 6 := by
  decide
