-- Prove2me | solution 1 for YMGWWPhase.winding_positivity_strict_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:49:38.127901+00:00
-- url     : https://prove2.me/submissions/18162901-287c-4512-bcde-35c80a5553f6

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution (z0 z1 zsu : Nat) (h1 : z1 > 0) (hge : zsu >= z0 + 2 * z1) :
    zsu > z0 := by omega
