-- Prove2me | solution 1 for RH1E6S12.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:34:20.84654+00:00
-- url     : https://prove2.me/submissions/0090913c-56cd-4b4a-94c2-665b3d9139b7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a0.hex_31.Thm_RH1E6S12_part_019_0
import Theorems.hex_20.hex_f5.Thm_RH1E6S12_part_019_1
import Theorems.hex_dd.hex_9e.Thm_RH1E6S12_part_019_2
import Theorems.hex_cb.hex_61.Thm_RH1E6S12_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_019 : RS5.BandZeros ((46558804274 : ℝ) / 65536) ((46594742541 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46558804274 : ℝ) / 65536) ((46594742541 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_019 <;> assumption
