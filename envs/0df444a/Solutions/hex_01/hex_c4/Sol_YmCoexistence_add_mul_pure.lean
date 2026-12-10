-- Prove2me | solution 1 for YmCoexistence.add_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:23:31.22576+00:00
-- url     : https://prove2.me/submissions/9f148ad0-6325-48a4-baa6-e901a479e32e

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  exact Nat.add_mul a b c
