-- Prove2me | solution 1 for RH1E6S02.group_021
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:00:46.314562+00:00
-- url     : https://prove2.me/submissions/0ae24c1f-b8f5-4076-b00e-8cc2db9e765c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e0.hex_02.Thm_RH1E6S02_part_021_0
import Theorems.hex_b2.hex_e0.Thm_RH1E6S02_part_021_1
import Theorems.hex_39.hex_81.Thm_RH1E6S02_part_021_2
import Theorems.hex_1a.hex_44.Thm_RH1E6S02_part_021_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_021 : RS5.BandZeros ((13951985852 : ℝ) / 65536) ((13992103438 : ℝ) / 65536) 1016 := by
  have g0 := part_021_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_021_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_021_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_021_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13951985852 : ℝ) / 65536) ((13992103438 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_021 <;> assumption
