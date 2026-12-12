-- Prove2me | solution 1 for ForgottenOrderV2.qutrit_example_2_neg1_neg1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:29:56.562335+00:00
-- url     : https://prove2.me/submissions/a607ef97-af98-4209-a4be-e9d9a8abf232

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution : imax (2 - (-1)) ((-1) - (-1)) = 3 ∧
    6 * ((iabs 2 + iabs (-1) + iabs (-1)) + 2 * iabs (-1)) = 36 := by
  unfold imax iabs; decide
