-- Prove2me | solution 1 for RH1E6S01.group_042
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:55:08.203307+00:00
-- url     : https://prove2.me/submissions/07ed5fc2-3e0c-46e8-9557-4b460d1bde69

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e2.hex_e4.Thm_RH1E6S01_part_042_0
import Theorems.hex_19.hex_4e.Thm_RH1E6S01_part_042_1
import Theorems.hex_1d.hex_de.Thm_RH1E6S01_part_042_2
import Theorems.hex_31.hex_a1.Thm_RH1E6S01_part_042_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_042 : RS5.BandZeros ((11559197612 : ℝ) / 65536) ((11600046375 : ℝ) / 65536) 1016 := by
  have g0 := part_042_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_042_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_042_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_042_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11559197612 : ℝ) / 65536) ((11600046375 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_042 <;> assumption
