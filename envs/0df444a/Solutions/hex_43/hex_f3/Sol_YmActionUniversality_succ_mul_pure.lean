-- Prove2me | solution 1 for YmActionUniversality.succ_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:47:24.598279+00:00
-- url     : https://prove2.me/submissions/5adf1b94-ab8f-4247-9d9a-1f9a9fd907b6

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a b : Nat) : Nat.succ a * b = a * b + b := Nat.succ_mul a b
