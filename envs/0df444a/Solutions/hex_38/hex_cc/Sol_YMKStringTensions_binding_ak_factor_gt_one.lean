-- Prove2me | solution 1 for YMKStringTensions.binding_ak_factor_gt_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:05:39.236372+00:00
-- url     : https://prove2.me/submissions/5a6d5d8c-bd91-4e85-92f9-fc8493a2daf8

import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions

theorem solution (N j : Nat) (hj : 1 <= j) (hjn : j < N) :
    N - j < N := by
  exact Nat.sub_lt (Nat.lt_trans (Nat.lt_of_lt_of_le Nat.zero_lt_one hj) hjn) (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
