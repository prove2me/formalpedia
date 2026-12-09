-- Prove2me | solution 1 for RH1E6S15.group_069
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T12:36:25.508523+00:00
-- url     : https://prove2.me/submissions/cb6ece55-ebb9-462e-a363-c59c88d82951

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_63.hex_42.Thm_RH1E6S15_part_069_0
import Theorems.hex_dd.hex_a9.Thm_RH1E6S15_part_069_1
import Theorems.hex_e2.hex_e5.Thm_RH1E6S15_part_069_2
import Theorems.hex_36.hex_e8.Thm_RH1E6S15_part_069_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_069 : RS5.BandZeros ((58144343278 : ℝ) / 65536) ((58179618398 : ℝ) / 65536) 1016 := by
  have g0 := part_069_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_069_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_069_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_069_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58144343278 : ℝ) / 65536) ((58179618398 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_069 <;> assumption
