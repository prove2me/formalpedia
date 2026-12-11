-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm09_h01_difference_linear_in_rho2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:01:09.587355+00:00
-- url     : https://prove2.me/submissions/d8e2011c-3e36-4660-a814-b369303466cd

import Mathlib.Tactic
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX
open NonTracialPetzIsingCollapse
theorem solution (b c u s r1 r2 : Int) :
    h01Num b c u s r1 - h01Num b c u s r2 = (b * u - s) * (r1 - r2) := by
  unfold h01Num; ring
