-- Prove2me | solution 1 for RH1E6S00.group_011
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T21:16:29.877982+00:00
-- url     : https://prove2.me/submissions/49acf7fa-6dda-4ddc-a0ca-6d2555649fc1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b9.hex_13.Thm_RH1E6S00_part_011_0
import Theorems.hex_d6.hex_ae.Thm_RH1E6S00_part_011_1
import Theorems.hex_84.hex_35.Thm_RH1E6S00_part_011_2
import Theorems.hex_e5.hex_64.Thm_RH1E6S00_part_011_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_011 : RS5.BandZeros ((7027544785 : ℝ) / 65536) ((7070452438 : ℝ) / 65536) 1016 := by
  have g0 := part_011_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_011_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_011_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_011_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((7027544785 : ℝ) / 65536) ((7070452438 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_011 <;> assumption
