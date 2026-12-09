-- Prove2me | solution 1 for RH1E6S12.part_074_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T16:55:57.159788+00:00
-- url     : https://prove2.me/submissions/d73f900a-aa7d-45f0-8822-f2b49c72124e

import Definitions.hex_70.hex_5c.Def_RH1E6S12_D074_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0598 : RS5.BandZeros ((48559646304 : ℝ) / 65536) ((48564110114 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0598.s0 RH1E6S12_0598.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0598.s0 RH1E6S12_0598.rest = RH1E6S12_0598.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0598.s0 :: RH1E6S12_0598.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0598.s0.t = ((48559646304 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0598.s0]
  have e1 : RH1E6S12_0598.sL.t = ((48564110114 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0598.sL]
  rw [e0, e1] at h
  exact h

theorem band_0599 : RS5.BandZeros ((48564110114 : ℝ) / 65536) ((48568599150 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0599.s0 RH1E6S12_0599.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0599.s0 RH1E6S12_0599.rest = RH1E6S12_0599.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0599.s0 :: RH1E6S12_0599.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0599.s0.t = ((48564110114 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0599.s0]
  have e1 : RH1E6S12_0599.sL.t = ((48568599150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0599.sL]
  rw [e0, e1] at h
  exact h

theorem part_074_3 : RS5.BandZeros ((48559646304 : ℝ) / 65536) ((48568599150 : ℝ) / 65536) 254 := by
  have g0 := band_0598
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0599
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48559646304 : ℝ) / 65536) ((48568599150 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_074_3 <;> assumption
