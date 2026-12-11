-- Prove2me | solution 2 for NonTracialPetzIsingCollapse.thm12_selective_healing_exact_annihilation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:01:36.12811+00:00
-- url     : https://prove2.me/submissions/8984cf3f-03ff-4e12-9b05-e5262cad9a87

import Mathlib.Tactic
import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX
open NonTracialPetzIsingCollapse
theorem solution (b u s r2 : Int)
    (htune : b * u * (r2 + 1) = s * (r2 - 1)) :
    h01Num b b u s r2 * (r2 + 1) = 0 := by
  unfold h01Num; linear_combination (r2 + 1) * htune
