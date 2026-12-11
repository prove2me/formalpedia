-- Prove2me | solution 2 for SLkWildCore.sl3_p5_witness_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:24:55.478687+00:00
-- url     : https://prove2.me/submissions/e31f15c7-6d39-401a-85ae-8cee417f1f44

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : checkSL3P5 = true := by decide
