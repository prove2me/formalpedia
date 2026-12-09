-- Prove2me | solution 1 for RH1E6S01.part_004_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:30:19.296777+00:00
-- url     : https://prove2.me/submissions/de89cbec-bf65-47c3-9842-0aca7d27e11e

import Definitions.hex_13.hex_e5.Def_RH1E6S01_D004_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0034 : RS5.BandZeros ((10006631872 : ℝ) / 65536) ((10011800189 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0034.s0 RH1E6S01_0034.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0034.s0 RH1E6S01_0034.rest = RH1E6S01_0034.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0034.s0 :: RH1E6S01_0034.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0034.s0.t = ((10006631872 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0034.s0]
  have e1 : RH1E6S01_0034.sL.t = ((10011800189 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0034.sL]
  rw [e0, e1] at h
  exact h

theorem band_0035 : RS5.BandZeros ((10011800189 : ℝ) / 65536) ((10016968242 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0035.s0 RH1E6S01_0035.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0035.s0 RH1E6S01_0035.rest = RH1E6S01_0035.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0035.s0 :: RH1E6S01_0035.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0035.s0.t = ((10011800189 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0035.s0]
  have e1 : RH1E6S01_0035.sL.t = ((10016968242 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0035.sL]
  rw [e0, e1] at h
  exact h

theorem part_004_1 : RS5.BandZeros ((10006631872 : ℝ) / 65536) ((10016968242 : ℝ) / 65536) 254 := by
  have g0 := band_0034
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0035
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10006631872 : ℝ) / 65536) ((10016968242 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_004_1 <;> assumption
