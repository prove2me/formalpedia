-- Prove2me | solution 1 for RH1E6S10.group_057
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:44:49.735943+00:00
-- url     : https://prove2.me/submissions/fdd384ee-47a7-4f50-9a8e-9fc080c2e87f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_68.hex_79.Thm_RH1E6S10_part_057_0
import Theorems.hex_ee.hex_6a.Thm_RH1E6S10_part_057_1
import Theorems.hex_f9.hex_58.Thm_RH1E6S10_part_057_2
import Theorems.hex_f6.hex_a7.Thm_RH1E6S10_part_057_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_057 : RS5.BandZeros ((41396557791 : ℝ) / 65536) ((41432869299 : ℝ) / 65536) 1016 := by
  have g0 := part_057_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_057_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_057_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_057_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41396557791 : ℝ) / 65536) ((41432869299 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_057 <;> assumption
