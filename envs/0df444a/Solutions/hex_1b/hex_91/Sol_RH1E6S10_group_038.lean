-- Prove2me | solution 1 for RH1E6S10.group_038
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T00:49:18.569048+00:00
-- url     : https://prove2.me/submissions/2bf0fef1-ba2f-46a9-a2d3-e4264b750ef2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cc.hex_52.Thm_RH1E6S10_part_038_0
import Theorems.hex_6c.hex_6b.Thm_RH1E6S10_part_038_1
import Theorems.hex_db.hex_df.Thm_RH1E6S10_part_038_2
import Theorems.hex_28.hex_23.Thm_RH1E6S10_part_038_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_038 : RS5.BandZeros ((40705931156 : ℝ) / 65536) ((40742322602 : ℝ) / 65536) 1016 := by
  have g0 := part_038_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_038_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_038_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_038_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40705931156 : ℝ) / 65536) ((40742322602 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_038 <;> assumption
