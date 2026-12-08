-- Prove2me | solution 2 for OV87.world_record_ratios
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:34:20.202482+00:00
-- url     : https://prove2.me/submissions/a5513562-9333-46ad-8375-2eded1413705

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    13 * 4 > 7 * 7 ∧    -- 13/7 > 7/4 (beats OV-86 Fano biplane!)
    7 * 3 > 4 * 5 ∧     -- 7/4 > 5/3 (OV-86 beats Yavari!)
    5 * 2 > 3 * 3 ∧     -- 5/3 > 3/2 (Yavari beats Teschner!)
    13 = 2 * 7 - 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
