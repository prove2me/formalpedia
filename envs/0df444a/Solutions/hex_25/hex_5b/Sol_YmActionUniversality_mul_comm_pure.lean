-- Prove2me | solution 1 for YmActionUniversality.mul_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:47:20.029191+00:00
-- url     : https://prove2.me/submissions/654a4242-e5ec-4fed-8f9c-1d64edc40793

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a b : Nat) : a * b = b * a := Nat.mul_comm a b
