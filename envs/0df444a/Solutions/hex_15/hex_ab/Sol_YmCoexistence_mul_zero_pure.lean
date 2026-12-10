-- Prove2me | solution 1 for YmCoexistence.mul_zero_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:21:50.205794+00:00
-- url     : https://prove2.me/submissions/cdc6ebe2-dbf9-4b35-92a9-844dab4411d1

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a : Nat) : a * 0 = 0 := by
  simp
