-- Prove2me | solution 1 for YmCoexistence.mul_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:26:16.172474+00:00
-- url     : https://prove2.me/submissions/f0f719bc-dee6-46f8-af75-13657fcc7388

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := Nat.mul_assoc a b c
