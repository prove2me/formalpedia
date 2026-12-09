-- Prove2me | solution 1 for RH1E6S17.group_076
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:05:21.991216+00:00
-- url     : https://prove2.me/submissions/4acb023b-79f1-4188-80de-4ce41434d430

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7e.hex_20.Thm_RH1E6S17_part_076_0
import Theorems.hex_23.hex_0f.Thm_RH1E6S17_part_076_1
import Theorems.hex_53.hex_bf.Thm_RH1E6S17_part_076_2
import Theorems.hex_6e.hex_da.Thm_RH1E6S17_part_076_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_076 : RS5.BandZeros ((64920500181 : ℝ) / 65536) ((64955447038 : ℝ) / 65536) 1016 := by
  have g0 := part_076_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_076_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_076_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_076_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64920500181 : ℝ) / 65536) ((64955447038 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_076 <;> assumption
