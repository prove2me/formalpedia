-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm09_h01_difference_linear_in_rho2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:57:18.620751+00:00
-- url     : https://prove2.me/submissions/e4926fbf-fa06-41ad-b159-a42c0ea631e7

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem solution (b c u s r1 r2 : Int) :
    h01Num b c u s r1 - h01Num b c u s r2 = (b * u - s) * (r1 - r2) := by
  unfold h01Num
  grind
