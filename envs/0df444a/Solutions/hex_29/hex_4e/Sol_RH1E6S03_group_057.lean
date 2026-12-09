-- Prove2me | solution 1 for RH1E6S03.group_057
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:29:14.225635+00:00
-- url     : https://prove2.me/submissions/671f2ecb-8e5c-412a-9cf6-cafd63941fa9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_94.hex_87.Thm_RH1E6S03_part_057_0
import Theorems.hex_36.hex_60.Thm_RH1E6S03_part_057_1
import Theorems.hex_a2.hex_1b.Thm_RH1E6S03_part_057_2
import Theorems.hex_3f.hex_bc.Thm_RH1E6S03_part_057_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_057 : RS5.BandZeros ((18621710858 : ℝ) / 65536) ((18660726187 : ℝ) / 65536) 1016 := by
  have g0 := part_057_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_057_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_057_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_057_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18621710858 : ℝ) / 65536) ((18660726187 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_057 <;> assumption
