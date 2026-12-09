-- Prove2me | solution 1 for RH1E6S12.group_016
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:25:45.093188+00:00
-- url     : https://prove2.me/submissions/39b67a8e-25f4-43f5-923e-890a7dd52c15

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d9.hex_37.Thm_RH1E6S12_part_016_0
import Theorems.hex_dd.hex_b0.Thm_RH1E6S12_part_016_1
import Theorems.hex_e3.hex_65.Thm_RH1E6S12_part_016_2
import Theorems.hex_9c.hex_01.Thm_RH1E6S12_part_016_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_016 : RS5.BandZeros ((46450928567 : ℝ) / 65536) ((46486884654 : ℝ) / 65536) 1016 := by
  have g0 := part_016_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_016_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_016_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_016_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46450928567 : ℝ) / 65536) ((46486884654 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_016 <;> assumption
