-- Prove2me | solution 1 for RH1E6S13.group_091
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:33:51.667424+00:00
-- url     : https://prove2.me/submissions/10204a93-4ad2-413e-bf04-17174f81bac1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e5.hex_e7.Thm_RH1E6S13_part_091_0
import Theorems.hex_0a.hex_d8.Thm_RH1E6S13_part_091_1
import Theorems.hex_5a.hex_93.Thm_RH1E6S13_part_091_2
import Theorems.hex_91.hex_16.Thm_RH1E6S13_part_091_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_091 : RS5.BandZeros ((52399756193 : ℝ) / 65536) ((52428800000 : ℝ) / 65536) 829 := by
  have g0 := part_091_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_091_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_091_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_091_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52399756193 : ℝ) / 65536) ((52428800000 : ℝ) / 65536) 829 := by
  apply RH1E6S13.group_091 <;> assumption
