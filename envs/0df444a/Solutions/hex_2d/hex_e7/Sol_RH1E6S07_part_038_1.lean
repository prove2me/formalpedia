-- Prove2me | solution 1 for RH1E6S07.part_038_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:44:13.486043+00:00
-- url     : https://prove2.me/submissions/ae881fac-cfda-4eec-9756-5f950d9196b8

import Definitions.hex_d8.hex_1b.Def_RH1E6S07_D038_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0306 : RS5.BandZeros ((30919600224 : ℝ) / 65536) ((30924257867 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0306.s0 RH1E6S07_0306.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0306.s0 RH1E6S07_0306.rest = RH1E6S07_0306.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0306.s0 :: RH1E6S07_0306.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0306.s0.t = ((30919600224 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0306.s0]
  have e1 : RH1E6S07_0306.sL.t = ((30924257867 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0306.sL]
  rw [e0, e1] at h
  exact h

theorem band_0307 : RS5.BandZeros ((30924257867 : ℝ) / 65536) ((30928927966 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0307.s0 RH1E6S07_0307.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0307.s0 RH1E6S07_0307.rest = RH1E6S07_0307.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0307.s0 :: RH1E6S07_0307.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0307.s0.t = ((30924257867 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0307.s0]
  have e1 : RH1E6S07_0307.sL.t = ((30928927966 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0307.sL]
  rw [e0, e1] at h
  exact h

theorem part_038_1 : RS5.BandZeros ((30919600224 : ℝ) / 65536) ((30928927966 : ℝ) / 65536) 254 := by
  have g0 := band_0306
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0307
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30919600224 : ℝ) / 65536) ((30928927966 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_038_1 <;> assumption
