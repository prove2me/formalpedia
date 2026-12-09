-- Prove2me | solution 1 for RH1E6S05.group_080
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:04:46.053022+00:00
-- url     : https://prove2.me/submissions/fe5ef984-7965-4262-b41a-d3638bdf8044

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ec.hex_46.Thm_RH1E6S05_part_080_0
import Theorems.hex_1a.hex_8c.Thm_RH1E6S05_part_080_1
import Theorems.hex_8d.hex_33.Thm_RH1E6S05_part_080_2
import Theorems.hex_02.hex_bb.Thm_RH1E6S05_part_080_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_080 : RS5.BandZeros ((25982615119 : ℝ) / 65536) ((26020465120 : ℝ) / 65536) 1016 := by
  have g0 := part_080_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_080_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_080_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_080_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25982615119 : ℝ) / 65536) ((26020465120 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_080 <;> assumption
