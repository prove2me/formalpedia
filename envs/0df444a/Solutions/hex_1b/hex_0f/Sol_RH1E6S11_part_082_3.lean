-- Prove2me | solution 1 for RH1E6S11.part_082_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:58:47.616674+00:00
-- url     : https://prove2.me/submissions/a145c021-8bf3-455c-ab92-d973d0967c36

import Definitions.hex_d1.hex_c1.Def_RH1E6S11_D082_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0662 : RS5.BandZeros ((45587700535 : ℝ) / 65536) ((45592203045 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0662.s0 RH1E6S11_0662.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0662.s0 RH1E6S11_0662.rest = RH1E6S11_0662.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0662.s0 :: RH1E6S11_0662.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0662.s0.t = ((45587700535 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0662.s0]
  have e1 : RH1E6S11_0662.sL.t = ((45592203045 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0662.sL]
  rw [e0, e1] at h
  exact h

theorem band_0663 : RS5.BandZeros ((45592203045 : ℝ) / 65536) ((45596687791 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0663.s0 RH1E6S11_0663.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0663.s0 RH1E6S11_0663.rest = RH1E6S11_0663.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0663.s0 :: RH1E6S11_0663.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0663.s0.t = ((45592203045 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0663.s0]
  have e1 : RH1E6S11_0663.sL.t = ((45596687791 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0663.sL]
  rw [e0, e1] at h
  exact h

theorem part_082_3 : RS5.BandZeros ((45587700535 : ℝ) / 65536) ((45596687791 : ℝ) / 65536) 254 := by
  have g0 := band_0662
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0663
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45587700535 : ℝ) / 65536) ((45596687791 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_082_3 <;> assumption
