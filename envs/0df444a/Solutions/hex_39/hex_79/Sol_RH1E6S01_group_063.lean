-- Prove2me | solution 1 for RH1E6S01.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:39:27.094705+00:00
-- url     : https://prove2.me/submissions/9aed1350-3761-4922-947d-6ceec40a5c66

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_aa.hex_77.Thm_RH1E6S01_part_063_0
import Theorems.hex_20.hex_67.Thm_RH1E6S01_part_063_1
import Theorems.hex_f6.hex_3a.Thm_RH1E6S01_part_063_2
import Theorems.hex_08.hex_10.Thm_RH1E6S01_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_063 : RS5.BandZeros ((12413966292 : ℝ) / 65536) ((12454513119 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12413966292 : ℝ) / 65536) ((12454513119 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_063 <;> assumption
