-- Prove2me | solution 1 for YmCoexistence.add_le_add_left_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:23:35.301352+00:00
-- url     : https://prove2.me/submissions/05056d1e-21d7-4045-a8c7-83090f64b27d

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := by
  omega
