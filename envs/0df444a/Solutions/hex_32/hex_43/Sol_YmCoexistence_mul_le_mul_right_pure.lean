-- Prove2me | solution 1 for YmCoexistence.mul_le_mul_right_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:26:37.363673+00:00
-- url     : https://prove2.me/submissions/f74101b1-af98-4b2d-9314-0ea6b0effc55

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : a * k ≤ b * k := Nat.mul_le_mul_right k h
