-- Prove2me | solution 1 for RH1E6S11.part_089_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:22:24.476406+00:00
-- url     : https://prove2.me/submissions/95e3d1c6-b350-4961-b422-f253ebc1513d

import Definitions.hex_8d.hex_ca.Def_RH1E6S11_D089_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0718 : RS5.BandZeros ((45839782296 : ℝ) / 65536) ((45844291529 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0718.s0 RH1E6S11_0718.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0718.s0 RH1E6S11_0718.rest = RH1E6S11_0718.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0718.s0 :: RH1E6S11_0718.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0718.s0.t = ((45839782296 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0718.s0]
  have e1 : RH1E6S11_0718.sL.t = ((45844291529 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0718.sL]
  rw [e0, e1] at h
  exact h

theorem band_0719 : RS5.BandZeros ((45844291529 : ℝ) / 65536) ((45848783006 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0719.s0 RH1E6S11_0719.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0719.s0 RH1E6S11_0719.rest = RH1E6S11_0719.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0719.s0 :: RH1E6S11_0719.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0719.s0.t = ((45844291529 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0719.s0]
  have e1 : RH1E6S11_0719.sL.t = ((45848783006 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0719.sL]
  rw [e0, e1] at h
  exact h

theorem part_089_3 : RS5.BandZeros ((45839782296 : ℝ) / 65536) ((45848783006 : ℝ) / 65536) 254 := by
  have g0 := band_0718
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0719
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45839782296 : ℝ) / 65536) ((45848783006 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_089_3 <;> assumption
