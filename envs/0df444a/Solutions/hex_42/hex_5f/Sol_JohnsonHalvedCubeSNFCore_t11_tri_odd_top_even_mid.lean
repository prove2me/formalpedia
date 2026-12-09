-- Prove2me | solution 1 for JohnsonHalvedCubeSNFCore.t11_tri_odd_top_even_mid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:28:47.422874+00:00
-- url     : https://prove2.me/submissions/c198b925-caba-4d07-8f8f-3dd81e3d78fc

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem solution (n : Nat) (hn : n >= 5) :
    n - 1 + 1 = n ∧ n - 2 + 2 = n := by omega
