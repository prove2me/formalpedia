-- Prove2me | solution 2 for GlobalRatioMonotonicity.phi_sym_minus_hD_main
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:35:56.341149+00:00
-- url     : https://prove2.me/submissions/95914a5c-5608-4abb-b497-65b7b3b9ec51

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (P Q : Rat) :
    phiSym P Q - (19 / 20 : Rat) * dPoly P Q =
      1 / 10 - (41 / 10 : Rat) * (P + Q) + 4 * (P * P + Q * Q + P * Q) := by
  unfold phiSym dPoly
  grind
