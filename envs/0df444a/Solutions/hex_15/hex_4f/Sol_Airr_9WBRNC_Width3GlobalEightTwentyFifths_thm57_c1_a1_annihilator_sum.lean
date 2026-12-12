-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm57_c1_a1_annihilator_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:48:23.822819+00:00
-- url     : https://prove2.me/submissions/750399ae-04ae-4ac0-9b93-8dec3dd78fd6

import Mathlib

theorem solution (c zA zB mu t : Int)
    (hsum : zA + zB = mu - t) :
    c * zA + c * zB = c * (mu - t) := by rw [← hsum]; ring
