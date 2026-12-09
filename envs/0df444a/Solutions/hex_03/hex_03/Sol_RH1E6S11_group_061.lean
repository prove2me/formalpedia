-- Prove2me | solution 1 for RH1E6S11.group_061
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:04:34.583335+00:00
-- url     : https://prove2.me/submissions/accce9ea-c482-456d-bb44-ead9a21d56e2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_52.hex_82.Thm_RH1E6S11_part_061_0
import Theorems.hex_f8.hex_03.Thm_RH1E6S11_part_061_1
import Theorems.hex_1c.hex_d7.Thm_RH1E6S11_part_061_2
import Theorems.hex_42.hex_b1.Thm_RH1E6S11_part_061_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_061 : RS5.BandZeros ((44803667690 : ℝ) / 65536) ((44839758308 : ℝ) / 65536) 1016 := by
  have g0 := part_061_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_061_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_061_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_061_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44803667690 : ℝ) / 65536) ((44839758308 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_061 <;> assumption
