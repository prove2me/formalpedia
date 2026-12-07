-- Prove2me | solution 1 for OV87.pg32_comp_gamma_le_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:31:46.225669+00:00
-- url     : https://prove2.me/submissions/37bb69de-f620-40a3-ac59-8c2eaab56300

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    dominatesBip compMask compMask [0, 1, 3] [7, 1, 3] = true := by
  decide
