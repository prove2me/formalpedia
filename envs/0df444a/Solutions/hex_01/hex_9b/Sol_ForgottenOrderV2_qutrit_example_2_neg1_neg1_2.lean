-- Prove2me | solution 2 for ForgottenOrderV2.qutrit_example_2_neg1_neg1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:32:39.550006+00:00
-- url     : https://prove2.me/submissions/6de83eae-2d2e-4134-aa90-96b179a03f14

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    imax (2 - (-1)) ((-1) - (-1)) = 3 ∧
    6 * ((iabs 2 + iabs (-1) + iabs (-1)) + 2 * iabs (-1)) = 36 := by
  decide
