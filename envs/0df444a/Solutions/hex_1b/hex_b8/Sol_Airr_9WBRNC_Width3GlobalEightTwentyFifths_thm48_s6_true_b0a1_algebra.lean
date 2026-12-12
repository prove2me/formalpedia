-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm48_s6_true_b0a1_algebra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:51:54.776646+00:00
-- url     : https://prove2.me/submissions/7a599925-fb75-4f14-98b3-fbce780afde3

import Mathlib

theorem solution (q z y v1 qbc t : Int) :
    (1 - q) * (y + v1 + qbc + 2 * t) + (1 - q) * (qbc + t) + (q - (1 - q) * z) * y
    = y + (1 - q) * (v1 + 2 * qbc - z * y + 3 * t) := by
  ring
