-- Prove2me | solution 1 for RH1E6S13.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T22:31:20.855354+00:00
-- url     : https://prove2.me/submissions/d5880707-c46e-417f-a2b6-5ec08a7097c6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1a.hex_70.Thm_RH1E6S13_part_033_0
import Theorems.hex_f7.hex_0f.Thm_RH1E6S13_part_033_1
import Theorems.hex_62.hex_3b.Thm_RH1E6S13_part_033_2
import Theorems.hex_27.hex_46.Thm_RH1E6S13_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_033 : RS5.BandZeros ((50331817370 : ℝ) / 65536) ((50367540884 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50331817370 : ℝ) / 65536) ((50367540884 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_033 <;> assumption
