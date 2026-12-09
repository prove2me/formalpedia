-- Prove2me | solution 1 for RH1E6S00.group_024
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T21:42:25.09594+00:00
-- url     : https://prove2.me/submissions/3a665c6e-c6b3-404a-a7ef-23f72081d251

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6c.hex_70.Thm_RH1E6S00_part_024_0
import Theorems.hex_10.hex_e2.Thm_RH1E6S00_part_024_1
import Theorems.hex_aa.hex_55.Thm_RH1E6S00_part_024_2
import Theorems.hex_17.hex_31.Thm_RH1E6S00_part_024_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_024 : RS5.BandZeros ((7583456922 : ℝ) / 65536) ((7626054074 : ℝ) / 65536) 1016 := by
  have g0 := part_024_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_024_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_024_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_024_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((7583456922 : ℝ) / 65536) ((7626054074 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_024 <;> assumption
