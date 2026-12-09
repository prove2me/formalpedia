-- Prove2me | solution 1 for RH1E6S11.part_086_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:07:27.750895+00:00
-- url     : https://prove2.me/submissions/20998a2b-a04a-482a-8e5a-468b2306d9d9

import Definitions.hex_ef.hex_c3.Def_RH1E6S11_D086_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0688 : RS5.BandZeros ((45704753377 : ℝ) / 65536) ((45709263755 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0688.s0 RH1E6S11_0688.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0688.s0 RH1E6S11_0688.rest = RH1E6S11_0688.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0688.s0 :: RH1E6S11_0688.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0688.s0.t = ((45704753377 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0688.s0]
  have e1 : RH1E6S11_0688.sL.t = ((45709263755 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0688.sL]
  rw [e0, e1] at h
  exact h

theorem band_0689 : RS5.BandZeros ((45709263755 : ℝ) / 65536) ((45713747511 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0689.s0 RH1E6S11_0689.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0689.s0 RH1E6S11_0689.rest = RH1E6S11_0689.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0689.s0 :: RH1E6S11_0689.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0689.s0.t = ((45709263755 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0689.s0]
  have e1 : RH1E6S11_0689.sL.t = ((45713747511 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0689.sL]
  rw [e0, e1] at h
  exact h

theorem part_086_0 : RS5.BandZeros ((45704753377 : ℝ) / 65536) ((45713747511 : ℝ) / 65536) 254 := by
  have g0 := band_0688
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0689
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45704753377 : ℝ) / 65536) ((45713747511 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_086_0 <;> assumption
