-- Prove2me | solution 1 for RH1E6S16.group_074
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:43:44.525527+00:00
-- url     : https://prove2.me/submissions/62b9866c-9c61-4f47-9171-73bc8042fcec

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_53.hex_95.Thm_RH1E6S16_part_074_0
import Theorems.hex_b6.hex_59.Thm_RH1E6S16_part_074_1
import Theorems.hex_51.hex_9c.Thm_RH1E6S16_part_074_2
import Theorems.hex_5a.hex_2b.Thm_RH1E6S16_part_074_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_074 : RS5.BandZeros ((61585293942 : ℝ) / 65536) ((61620380735 : ℝ) / 65536) 1016 := by
  have g0 := part_074_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_074_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_074_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_074_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61585293942 : ℝ) / 65536) ((61620380735 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_074 <;> assumption
