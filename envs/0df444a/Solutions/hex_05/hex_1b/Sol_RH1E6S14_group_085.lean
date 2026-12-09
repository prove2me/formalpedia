-- Prove2me | solution 1 for RH1E6S14.group_085
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:34:21.188434+00:00
-- url     : https://prove2.me/submissions/6b6a35de-13f9-441d-b2a9-0f729f7a9be6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8b.hex_58.Thm_RH1E6S14_part_085_0
import Theorems.hex_a5.hex_0d.Thm_RH1E6S14_part_085_1
import Theorems.hex_a6.hex_90.Thm_RH1E6S14_part_085_2
import Theorems.hex_c0.hex_dc.Thm_RH1E6S14_part_085_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_085 : RS5.BandZeros ((55446838254 : ℝ) / 65536) ((55482271101 : ℝ) / 65536) 1016 := by
  have g0 := part_085_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_085_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_085_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_085_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55446838254 : ℝ) / 65536) ((55482271101 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_085 <;> assumption
