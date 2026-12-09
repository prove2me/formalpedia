-- Prove2me | solution 1 for RH1E6S08.group_037
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:57:11.170715+00:00
-- url     : https://prove2.me/submissions/1f302aa1-1c11-4a55-bd67-892cad4c7801

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_44.hex_f7.Thm_RH1E6S08_part_037_0
import Theorems.hex_a7.hex_17.Thm_RH1E6S08_part_037_1
import Theorems.hex_1d.hex_11.Thm_RH1E6S08_part_037_2
import Theorems.hex_e5.hex_e1.Thm_RH1E6S08_part_037_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_037 : RS5.BandZeros ((34137267344 : ℝ) / 65536) ((34174217880 : ℝ) / 65536) 1016 := by
  have g0 := part_037_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_037_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_037_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_037_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34137267344 : ℝ) / 65536) ((34174217880 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_037 <;> assumption
