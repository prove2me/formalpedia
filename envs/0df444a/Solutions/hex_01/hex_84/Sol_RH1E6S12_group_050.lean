-- Prove2me | solution 1 for RH1E6S12.group_050
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T10:02:33.741526+00:00
-- url     : https://prove2.me/submissions/3d7c2fe4-e28d-4d73-a737-356e81a6d454

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_06.hex_7a.Thm_RH1E6S12_part_050_0
import Theorems.hex_54.hex_70.Thm_RH1E6S12_part_050_1
import Theorems.hex_dd.hex_ac.Thm_RH1E6S12_part_050_2
import Theorems.hex_2f.hex_36.Thm_RH1E6S12_part_050_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_050 : RS5.BandZeros ((47672264753 : ℝ) / 65536) ((47708136872 : ℝ) / 65536) 1016 := by
  have g0 := part_050_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_050_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_050_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_050_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47672264753 : ℝ) / 65536) ((47708136872 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_050 <;> assumption
