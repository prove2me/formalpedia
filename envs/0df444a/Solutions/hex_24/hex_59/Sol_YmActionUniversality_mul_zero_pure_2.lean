-- Prove2me | solution 2 for YmActionUniversality.mul_zero_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:48:14.420598+00:00
-- url     : https://prove2.me/submissions/3b193f46-2dd6-43b4-b5f5-ff5149b24c23

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a : Nat) : a * 0 = 0 := rfl
