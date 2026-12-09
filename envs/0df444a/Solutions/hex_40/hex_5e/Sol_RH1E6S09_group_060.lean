-- Prove2me | solution 1 for RH1E6S09.group_060
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:26:25.174903+00:00
-- url     : https://prove2.me/submissions/e327c220-2908-4b32-ab24-0cda08d9a847

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_5d.hex_2c.Thm_RH1E6S09_part_060_0
import Theorems.hex_1d.hex_9d.Thm_RH1E6S09_part_060_1
import Theorems.hex_0a.hex_1b.Thm_RH1E6S09_part_060_2
import Theorems.hex_97.hex_5b.Thm_RH1E6S09_part_060_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_060 : RS5.BandZeros ((38244823030 : ℝ) / 65536) ((38281379578 : ℝ) / 65536) 1016 := by
  have g0 := part_060_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_060_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_060_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_060_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38244823030 : ℝ) / 65536) ((38281379578 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_060 <;> assumption
