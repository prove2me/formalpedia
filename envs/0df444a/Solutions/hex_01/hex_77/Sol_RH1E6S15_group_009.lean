-- Prove2me | solution 1 for RH1E6S15.group_009
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T08:33:38.465504+00:00
-- url     : https://prove2.me/submissions/2419741f-0cf7-41cf-a694-a2aaaf591a5a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_10.hex_c6.Thm_RH1E6S15_part_009_0
import Theorems.hex_05.hex_7a.Thm_RH1E6S15_part_009_1
import Theorems.hex_6a.hex_22.Thm_RH1E6S15_part_009_2
import Theorems.hex_47.hex_4f.Thm_RH1E6S15_part_009_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_009 : RS5.BandZeros ((56024171664 : ℝ) / 65536) ((56059553844 : ℝ) / 65536) 1016 := by
  have g0 := part_009_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_009_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_009_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_009_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56024171664 : ℝ) / 65536) ((56059553844 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_009 <;> assumption
