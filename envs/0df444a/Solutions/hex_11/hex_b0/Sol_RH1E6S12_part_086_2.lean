-- Prove2me | solution 1 for RH1E6S12.part_086_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:30:35.409923+00:00
-- url     : https://prove2.me/submissions/fdb44af1-e899-49fa-9987-7f827cabfe80

import Definitions.hex_39.hex_c1.Def_RH1E6S12_D086_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0692 : RS5.BandZeros ((48980435286 : ℝ) / 65536) ((48984919722 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0692.s0 RH1E6S12_0692.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0692.s0 RH1E6S12_0692.rest = RH1E6S12_0692.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0692.s0 :: RH1E6S12_0692.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0692.s0.t = ((48980435286 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0692.s0]
  have e1 : RH1E6S12_0692.sL.t = ((48984919722 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0692.sL]
  rw [e0, e1] at h
  exact h

theorem band_0693 : RS5.BandZeros ((48984919722 : ℝ) / 65536) ((48989377229 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0693.s0 RH1E6S12_0693.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0693.s0 RH1E6S12_0693.rest = RH1E6S12_0693.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0693.s0 :: RH1E6S12_0693.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0693.s0.t = ((48984919722 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0693.s0]
  have e1 : RH1E6S12_0693.sL.t = ((48989377229 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0693.sL]
  rw [e0, e1] at h
  exact h

theorem part_086_2 : RS5.BandZeros ((48980435286 : ℝ) / 65536) ((48989377229 : ℝ) / 65536) 254 := by
  have g0 := band_0692
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0693
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48980435286 : ℝ) / 65536) ((48989377229 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_086_2 <;> assumption
