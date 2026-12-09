-- Prove2me | solution 1 for RH1E6S07.part_067_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T02:07:04.064656+00:00
-- url     : https://prove2.me/submissions/0cb629f2-3f22-4f7a-be18-37518394dcc1

import Definitions.hex_6e.hex_29.Def_RH1E6S07_D067_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0542 : RS5.BandZeros ((32017234419 : ℝ) / 65536) ((32021868358 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0542.s0 RH1E6S07_0542.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0542.s0 RH1E6S07_0542.rest = RH1E6S07_0542.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0542.s0 :: RH1E6S07_0542.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0542.s0.t = ((32017234419 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0542.s0]
  have e1 : RH1E6S07_0542.sL.t = ((32021868358 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0542.sL]
  rw [e0, e1] at h
  exact h

theorem band_0543 : RS5.BandZeros ((32021868358 : ℝ) / 65536) ((32026513632 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0543.s0 RH1E6S07_0543.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0543.s0 RH1E6S07_0543.rest = RH1E6S07_0543.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0543.s0 :: RH1E6S07_0543.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0543.s0.t = ((32021868358 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0543.s0]
  have e1 : RH1E6S07_0543.sL.t = ((32026513632 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0543.sL]
  rw [e0, e1] at h
  exact h

theorem part_067_3 : RS5.BandZeros ((32017234419 : ℝ) / 65536) ((32026513632 : ℝ) / 65536) 254 := by
  have g0 := band_0542
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0543
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32017234419 : ℝ) / 65536) ((32026513632 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_067_3 <;> assumption
