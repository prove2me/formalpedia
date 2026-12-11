-- Prove2me | solution 1 for AllRLorentzKKTHamming.turan_ud_higman_sims_strict_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:43:02.019723+00:00
-- url     : https://prove2.me/submissions/9cdc4046-14f0-4c9e-820d-9edebb3e87fd

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution :
    (22 : Int) * 64 < 50 ^ 2 := by decide
