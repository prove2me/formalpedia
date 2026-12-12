-- Prove2me | solution 2 for WelshChromaticSharp.clique_sum_non_closure_at_omega2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:09:46.104915+00:00
-- url     : https://prove2.me/submissions/ad262765-44d0-4093-b3a1-65b476d08559

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution :
    selfCliqueSumFail10 pC5_10 0 21 = true ∧
    selfCliqueSumFail10 pC5_10 1 21 = true ∧
    selfCliqueSumFail10 pC5_10 2 21 = true ∧
    selfCliqueSumFail10 pK23_10 2 21 = true ∧
    selfCliqueSumFail10 pK34_10 2 21 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
