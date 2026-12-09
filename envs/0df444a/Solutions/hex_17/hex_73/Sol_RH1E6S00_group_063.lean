-- Prove2me | solution 1 for RH1E6S00.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:01:40.769172+00:00
-- url     : https://prove2.me/submissions/3b7c918a-25af-42ed-b70f-985cce1be2a1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_44.hex_9e.Thm_RH1E6S00_part_063_0
import Theorems.hex_8f.hex_cf.Thm_RH1E6S00_part_063_1
import Theorems.hex_02.hex_69.Thm_RH1E6S00_part_063_2
import Theorems.hex_75.hex_b4.Thm_RH1E6S00_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_063 : RS5.BandZeros ((9227844020 : ℝ) / 65536) ((9269598844 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((9227844020 : ℝ) / 65536) ((9269598844 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_063 <;> assumption
