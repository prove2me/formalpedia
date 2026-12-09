-- Prove2me | solution 1 for RH1E6S16.group_018
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:17:22.921833+00:00
-- url     : https://prove2.me/submissions/d0d54a05-db9d-4098-99e4-a551a9971335

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cf.hex_a2.Thm_RH1E6S16_part_018_0
import Theorems.hex_5a.hex_06.Thm_RH1E6S16_part_018_1
import Theorems.hex_28.hex_fd.Thm_RH1E6S16_part_018_2
import Theorems.hex_56.hex_35.Thm_RH1E6S16_part_018_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_018 : RS5.BandZeros ((59616427122 : ℝ) / 65536) ((59651615895 : ℝ) / 65536) 1016 := by
  have g0 := part_018_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_018_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_018_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_018_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59616427122 : ℝ) / 65536) ((59651615895 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_018 <;> assumption
