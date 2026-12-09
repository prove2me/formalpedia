-- Prove2me | solution 1 for RH1E6S01.group_073
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:00:56.205189+00:00
-- url     : https://prove2.me/submissions/1991a36b-1478-44f4-9738-2ff45c3b6e7f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_98.hex_47.Thm_RH1E6S01_part_073_0
import Theorems.hex_6e.hex_95.Thm_RH1E6S01_part_073_1
import Theorems.hex_fe.hex_78.Thm_RH1E6S01_part_073_2
import Theorems.hex_43.hex_b3.Thm_RH1E6S01_part_073_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_073 : RS5.BandZeros ((12818964825 : ℝ) / 65536) ((12859396023 : ℝ) / 65536) 1016 := by
  have g0 := part_073_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_073_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_073_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_073_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12818964825 : ℝ) / 65536) ((12859396023 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_073 <;> assumption
