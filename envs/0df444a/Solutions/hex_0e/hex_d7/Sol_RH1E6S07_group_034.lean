-- Prove2me | solution 1 for RH1E6S07.group_034
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:44:07.766292+00:00
-- url     : https://prove2.me/submissions/3f3c0e4b-e12e-4ceb-82c2-45f310caec33

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0d.hex_fd.Thm_RH1E6S07_part_034_0
import Theorems.hex_ca.hex_ac.Thm_RH1E6S07_part_034_1
import Theorems.hex_77.hex_28.Thm_RH1E6S07_part_034_2
import Theorems.hex_b3.hex_18.Thm_RH1E6S07_part_034_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_034 : RS5.BandZeros ((30761187120 : ℝ) / 65536) ((30798475608 : ℝ) / 65536) 1016 := by
  have g0 := part_034_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_034_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_034_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_034_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30761187120 : ℝ) / 65536) ((30798475608 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_034 <;> assumption
