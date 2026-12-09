-- Prove2me | solution 1 for RH1E6S13.group_079
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:07:43.864982+00:00
-- url     : https://prove2.me/submissions/5e53ec07-38d1-47ac-aba8-ce5a2558485b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_fd.hex_ee.Thm_RH1E6S13_part_079_0
import Theorems.hex_e5.hex_14.Thm_RH1E6S13_part_079_1
import Theorems.hex_79.hex_1c.Thm_RH1E6S13_part_079_2
import Theorems.hex_ad.hex_ac.Thm_RH1E6S13_part_079_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_079 : RS5.BandZeros ((51972494843 : ℝ) / 65536) ((52008112074 : ℝ) / 65536) 1016 := by
  have g0 := part_079_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_079_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_079_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_079_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51972494843 : ℝ) / 65536) ((52008112074 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_079 <;> assumption
