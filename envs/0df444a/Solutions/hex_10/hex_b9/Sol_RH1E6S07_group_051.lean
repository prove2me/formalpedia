-- Prove2me | solution 1 for RH1E6S07.group_051
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:31:16.994874+00:00
-- url     : https://prove2.me/submissions/dc7e48ab-bf6c-4028-893a-8b5a8b3444c9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8a.hex_09.Thm_RH1E6S07_part_051_0
import Theorems.hex_a7.hex_ce.Thm_RH1E6S07_part_051_1
import Theorems.hex_25.hex_85.Thm_RH1E6S07_part_051_2
import Theorems.hex_8b.hex_aa.Thm_RH1E6S07_part_051_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_051 : RS5.BandZeros ((31394428203 : ℝ) / 65536) ((31431639859 : ℝ) / 65536) 1016 := by
  have g0 := part_051_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_051_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_051_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_051_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31394428203 : ℝ) / 65536) ((31431639859 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_051 <;> assumption
