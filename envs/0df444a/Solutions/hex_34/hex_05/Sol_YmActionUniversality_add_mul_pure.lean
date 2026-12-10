-- Prove2me | solution 1 for YmActionUniversality.add_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:47:22.852828+00:00
-- url     : https://prove2.me/submissions/8b14f05a-d228-4583-b9ce-1c2fb7188f2f

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := Nat.add_mul a b c
