-- Prove2me | solution 1 for RH1E6S02.group_078
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:59:43.215478+00:00
-- url     : https://prove2.me/submissions/d2481a1d-d642-46da-99a3-0520b009d8a7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_87.hex_4c.Thm_RH1E6S02_part_078_0
import Theorems.hex_25.hex_8e.Thm_RH1E6S02_part_078_1
import Theorems.hex_5d.hex_9a.Thm_RH1E6S02_part_078_2
import Theorems.hex_5b.hex_6c.Thm_RH1E6S02_part_078_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_078 : RS5.BandZeros ((16221400991 : ℝ) / 65536) ((16260939659 : ℝ) / 65536) 1016 := by
  have g0 := part_078_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_078_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_078_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_078_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((16221400991 : ℝ) / 65536) ((16260939659 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_078 <;> assumption
