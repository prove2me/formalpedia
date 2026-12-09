-- Prove2me | solution 1 for RH1E6S16.part_084_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:12:25.302433+00:00
-- url     : https://prove2.me/submissions/0bd2ddaa-92eb-45ac-ad57-b8758346689f

import Definitions.hex_3d.hex_51.Def_RH1E6S16_D084_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0678 : RS5.BandZeros ((61962622756 : ℝ) / 65536) ((61967021550 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0678.s0 RH1E6S16_0678.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0678.s0 RH1E6S16_0678.rest = RH1E6S16_0678.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0678.s0 :: RH1E6S16_0678.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0678.s0.t = ((61962622756 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0678.s0]
  have e1 : RH1E6S16_0678.sL.t = ((61967021550 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0678.sL]
  rw [e0, e1] at h
  exact h

theorem band_0679 : RS5.BandZeros ((61967021550 : ℝ) / 65536) ((61971413219 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0679.s0 RH1E6S16_0679.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0679.s0 RH1E6S16_0679.rest = RH1E6S16_0679.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0679.s0 :: RH1E6S16_0679.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0679.s0.t = ((61967021550 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0679.s0]
  have e1 : RH1E6S16_0679.sL.t = ((61971413219 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0679.sL]
  rw [e0, e1] at h
  exact h

theorem part_084_3 : RS5.BandZeros ((61962622756 : ℝ) / 65536) ((61971413219 : ℝ) / 65536) 254 := by
  have g0 := band_0678
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0679
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61962622756 : ℝ) / 65536) ((61971413219 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_084_3 <;> assumption
