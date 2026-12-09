-- Prove2me | solution 1 for RH1E6S17.group_090
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:46:54.216664+00:00
-- url     : https://prove2.me/submissions/e396ef18-df98-488b-aa34-e6d9bb7f66fb

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_02.hex_32.Thm_RH1E6S17_part_090_0
import Theorems.hex_b2.hex_7d.Thm_RH1E6S17_part_090_1
import Theorems.hex_b0.hex_08.Thm_RH1E6S17_part_090_2
import Theorems.hex_b2.hex_dd.Thm_RH1E6S17_part_090_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_090 : RS5.BandZeros ((65409742557 : ℝ) / 65536) ((65444667512 : ℝ) / 65536) 1016 := by
  have g0 := part_090_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_090_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_090_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_090_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65409742557 : ℝ) / 65536) ((65444667512 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_090 <;> assumption
