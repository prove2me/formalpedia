-- Prove2me | solution 1 for YMKStringTensions.antibinding_sk_factor_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:05:56.158998+00:00
-- url     : https://prove2.me/submissions/5846a725-8b15-44fc-a458-08b4a4869fae

import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions

theorem solution (N j : Nat) (hj : 1 <= j) :
    N < N + j := by
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
