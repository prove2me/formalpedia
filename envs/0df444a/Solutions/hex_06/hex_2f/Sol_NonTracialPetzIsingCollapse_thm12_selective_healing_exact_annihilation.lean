-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm12_selective_healing_exact_annihilation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:58:03.068983+00:00
-- url     : https://prove2.me/submissions/8de9565b-d397-4050-9b92-ba1ba993e765

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (b u s r2 : Int)
    (htune : b * u * (r2 + 1) = s * (r2 - 1)) :
    h01Num b b u s r2 * (r2 + 1) = 0 := by
  unfold h01Num
  grind
