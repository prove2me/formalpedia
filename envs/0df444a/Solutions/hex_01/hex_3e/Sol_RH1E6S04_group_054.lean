-- Prove2me | solution 1 for RH1E6S04.group_054
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:35:15.856104+00:00
-- url     : https://prove2.me/submissions/e112db02-afed-4d29-a801-1c9ad7b1dd2f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c4.hex_1b.Thm_RH1E6S04_part_054_0
import Theorems.hex_bb.hex_e7.Thm_RH1E6S04_part_054_1
import Theorems.hex_55.hex_e6.Thm_RH1E6S04_part_054_2
import Theorems.hex_3e.hex_87.Thm_RH1E6S04_part_054_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_054 : RS5.BandZeros ((21747802163 : ℝ) / 65536) ((21786280287 : ℝ) / 65536) 1016 := by
  have g0 := part_054_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_054_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_054_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_054_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21747802163 : ℝ) / 65536) ((21786280287 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_054 <;> assumption
