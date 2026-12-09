-- Prove2me | solution 1 for RH1E6S06.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T21:18:32.327353+00:00
-- url     : https://prove2.me/submissions/9ea8fb78-2f12-4573-a460-f04448630c8f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0d.hex_0e.Thm_RH1E6S06_part_063_0
import Theorems.hex_ad.hex_16.Thm_RH1E6S06_part_063_1
import Theorems.hex_dd.hex_bc.Thm_RH1E6S06_part_063_2
import Theorems.hex_33.hex_3d.Thm_RH1E6S06_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_063 : RS5.BandZeros ((28587774563 : ℝ) / 65536) ((28625300689 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28587774563 : ℝ) / 65536) ((28625300689 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_063 <;> assumption
