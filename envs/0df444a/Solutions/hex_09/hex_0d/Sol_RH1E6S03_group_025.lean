-- Prove2me | solution 1 for RH1E6S03.group_025
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:22:51.081486+00:00
-- url     : https://prove2.me/submissions/67d3e756-2fb4-42bc-a4f4-a7570a383944

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_df.hex_36.Thm_RH1E6S03_part_025_0
import Theorems.hex_06.hex_1c.Thm_RH1E6S03_part_025_1
import Theorems.hex_c9.hex_bf.Thm_RH1E6S03_part_025_2
import Theorems.hex_06.hex_a3.Thm_RH1E6S03_part_025_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_025 : RS5.BandZeros ((17368767506 : ℝ) / 65536) ((17408047350 : ℝ) / 65536) 1016 := by
  have g0 := part_025_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_025_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_025_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_025_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17368767506 : ℝ) / 65536) ((17408047350 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_025 <;> assumption
