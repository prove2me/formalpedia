-- Prove2me | solution 1 for JohnsonHalvedCubeSNFCore.t14_schur_det_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:29:37.167913+00:00
-- url     : https://prove2.me/submissions/d3c809fe-a521-4092-933d-fe6fcd163cef

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem solution (d : Nat) (hd : d >= 4) :
    2 * (d - 1) - (d - 2) = d := by omega
