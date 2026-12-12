-- Prove2me | solution 2 for ForgottenOrderV2.weyl_adjacent_gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:31:04.100929+00:00
-- url     : https://prove2.me/submissions/f6ae6706-9e14-43dd-bc2f-bccfec9592d8

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (q1 q2 m1 m2 m3 : Int)
    (hm1 : m1 ≤ q1) (hm2l : -q2 ≤ m2) (hm2u : m2 ≤ q2) (hm3 : -q1 ≤ m3) :
    imax (m1 - m2) (m2 - m3) ≤ q1 + q2 := by
  unfold imax
  split <;> omega
