-- Prove2me | solution 1 for RH1E6S08.group_001
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:08:56.389463+00:00
-- url     : https://prove2.me/submissions/96f2e424-a25d-4a37-b408-ec5ab3609102

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e9.hex_9d.Thm_RH1E6S08_part_001_0
import Theorems.hex_26.hex_0d.Thm_RH1E6S08_part_001_1
import Theorems.hex_fd.hex_33.Thm_RH1E6S08_part_001_2
import Theorems.hex_97.hex_6e.Thm_RH1E6S08_part_001_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_001 : RS5.BandZeros ((32805104978 : ℝ) / 65536) ((32842162441 : ℝ) / 65536) 1016 := by
  have g0 := part_001_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_001_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_001_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_001_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((32805104978 : ℝ) / 65536) ((32842162441 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_001 <;> assumption
