-- Prove2me | solution 1 for RH1E6S04.group_075
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:49:41.709169+00:00
-- url     : https://prove2.me/submissions/936737e3-28e7-464d-909b-0d45a24492b6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8a.hex_76.Thm_RH1E6S04_part_075_0
import Theorems.hex_9b.hex_58.Thm_RH1E6S04_part_075_1
import Theorems.hex_da.hex_79.Thm_RH1E6S04_part_075_2
import Theorems.hex_a9.hex_aa.Thm_RH1E6S04_part_075_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_075 : RS5.BandZeros ((22554360475 : ℝ) / 65536) ((22592691442 : ℝ) / 65536) 1016 := by
  have g0 := part_075_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_075_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_075_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_075_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22554360475 : ℝ) / 65536) ((22592691442 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_075 <;> assumption
