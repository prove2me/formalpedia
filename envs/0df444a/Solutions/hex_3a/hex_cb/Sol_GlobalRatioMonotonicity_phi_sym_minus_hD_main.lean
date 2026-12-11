-- Prove2me | solution 1 for GlobalRatioMonotonicity.phi_sym_minus_hD_main
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:26:58.530359+00:00
-- url     : https://prove2.me/submissions/0e415591-a66f-4828-9485-7947d3463bc6

import Mathlib.Tactic.Ring
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (P Q : Rat) :
    phiSym P Q - (19 / 20 : Rat) * dPoly P Q =
      1 / 10 - (41 / 10 : Rat) * (P + Q) + 4 * (P * P + Q * Q + P * Q) := by
  unfold phiSym dPoly; ring
