-- Prove2me | solution 1 for RH1E6S10.group_024
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T00:57:26.271097+00:00
-- url     : https://prove2.me/submissions/f7de650d-363a-4015-b383-c3c45f7bee22

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2f.hex_7e.Thm_RH1E6S10_part_024_0
import Theorems.hex_39.hex_0f.Thm_RH1E6S10_part_024_1
import Theorems.hex_f4.hex_f0.Thm_RH1E6S10_part_024_2
import Theorems.hex_cf.hex_a3.Thm_RH1E6S10_part_024_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_024 : RS5.BandZeros ((40196412264 : ℝ) / 65536) ((40232816709 : ℝ) / 65536) 1016 := by
  have g0 := part_024_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_024_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_024_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_024_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40196412264 : ℝ) / 65536) ((40232816709 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_024 <;> assumption
