-- Prove2me | solution 1 for ForgottenOrderV2.weyl_adjacent_gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:29:59.143353+00:00
-- url     : https://prove2.me/submissions/919b15ab-b097-4c3e-8847-fb54327b0cac

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (q1 q2 m1 m2 m3 : Int)
    (hm1 : m1 ≤ q1) (hm2l : -q2 ≤ m2) (hm2u : m2 ≤ q2) (hm3 : -q1 ≤ m3) :
    imax (m1 - m2) (m2 - m3) ≤ q1 + q2 := by
  unfold imax; repeat (split)
  all_goals omega
