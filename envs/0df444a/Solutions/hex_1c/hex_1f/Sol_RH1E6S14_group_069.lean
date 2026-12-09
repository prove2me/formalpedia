-- Prove2me | solution 1 for RH1E6S14.group_069
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:38:09.384529+00:00
-- url     : https://prove2.me/submissions/70cc332f-2c96-46f5-84f1-3792605b5d6d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1c.hex_21.Thm_RH1E6S14_part_069_0
import Theorems.hex_91.hex_4e.Thm_RH1E6S14_part_069_1
import Theorems.hex_fa.hex_06.Thm_RH1E6S14_part_069_2
import Theorems.hex_5d.hex_0d.Thm_RH1E6S14_part_069_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_069 : RS5.BandZeros ((54879834798 : ℝ) / 65536) ((54915276371 : ℝ) / 65536) 1016 := by
  have g0 := part_069_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_069_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_069_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_069_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54879834798 : ℝ) / 65536) ((54915276371 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_069 <;> assumption
