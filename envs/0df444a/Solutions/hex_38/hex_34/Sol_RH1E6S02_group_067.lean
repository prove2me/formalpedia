-- Prove2me | solution 1 for RH1E6S02.group_067
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:40:17.127071+00:00
-- url     : https://prove2.me/submissions/5b741f20-48aa-4ee0-b9c0-bbe573f54678

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_47.hex_f1.Thm_RH1E6S02_part_067_0
import Theorems.hex_04.hex_de.Thm_RH1E6S02_part_067_1
import Theorems.hex_dd.hex_74.Thm_RH1E6S02_part_067_2
import Theorems.hex_e5.hex_45.Thm_RH1E6S02_part_067_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_067 : RS5.BandZeros ((15785917668 : ℝ) / 65536) ((15825568833 : ℝ) / 65536) 1016 := by
  have g0 := part_067_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_067_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_067_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_067_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15785917668 : ℝ) / 65536) ((15825568833 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_067 <;> assumption
