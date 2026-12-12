-- Prove2me | solution 1 for WelshChromaticSharp.clique_sum_non_closure_at_omega2
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:07:48.219758+00:00
-- url     : https://prove2.me/submissions/c39976cd-5c95-4bf8-bbae-eec3c5660818

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution :
    selfCliqueSumFail10 pC5_10 0 21 = true ∧
    selfCliqueSumFail10 pC5_10 1 21 = true ∧
    selfCliqueSumFail10 pC5_10 2 21 = true ∧
    selfCliqueSumFail10 pK23_10 2 21 = true ∧
    selfCliqueSumFail10 pK34_10 2 21 = true := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩
