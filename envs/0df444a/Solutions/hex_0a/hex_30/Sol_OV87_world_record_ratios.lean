-- Prove2me | solution 1 for OV87.world_record_ratios
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:35:02.909404+00:00
-- url     : https://prove2.me/submissions/8a53010c-655a-4d3a-800f-245ed3570ccc

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    13 * 4 > 7 * 7 ∧    -- 13/7 > 7/4 (beats OV-86 Fano biplane!)
    7 * 3 > 4 * 5 ∧     -- 7/4 > 5/3 (OV-86 beats Yavari!)
    5 * 2 > 3 * 3 ∧     -- 5/3 > 3/2 (Yavari beats Teschner!)
    13 = 2 * 7 - 1 := by
  decide
