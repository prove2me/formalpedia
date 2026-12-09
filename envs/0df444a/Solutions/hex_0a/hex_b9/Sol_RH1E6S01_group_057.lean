-- Prove2me | solution 1 for RH1E6S01.group_057
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:27:27.918598+00:00
-- url     : https://prove2.me/submissions/70544570-4450-4eef-8814-c2c701603afb

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ce.hex_60.Thm_RH1E6S01_part_057_0
import Theorems.hex_f7.hex_2b.Thm_RH1E6S01_part_057_1
import Theorems.hex_9b.hex_21.Thm_RH1E6S01_part_057_2
import Theorems.hex_e3.hex_aa.Thm_RH1E6S01_part_057_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_057 : RS5.BandZeros ((12170363671 : ℝ) / 65536) ((12210978409 : ℝ) / 65536) 1016 := by
  have g0 := part_057_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_057_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_057_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_057_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12170363671 : ℝ) / 65536) ((12210978409 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_057 <;> assumption
