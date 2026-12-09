-- Prove2me | solution 1 for RH1E6S17.group_062
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T23:17:15.104384+00:00
-- url     : https://prove2.me/submissions/4aa8eb8a-98f5-4515-9b9a-d530838e1e0f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_56.hex_33.Thm_RH1E6S17_part_062_0
import Theorems.hex_5d.hex_08.Thm_RH1E6S17_part_062_1
import Theorems.hex_78.hex_e0.Thm_RH1E6S17_part_062_2
import Theorems.hex_99.hex_cb.Thm_RH1E6S17_part_062_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_062 : RS5.BandZeros ((64430958152 : ℝ) / 65536) ((64465935724 : ℝ) / 65536) 1016 := by
  have g0 := part_062_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_062_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_062_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_062_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64430958152 : ℝ) / 65536) ((64465935724 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_062 <;> assumption
