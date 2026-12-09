-- Prove2me | solution 1 for RH1E6S03.part_073_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:58:51.689868+00:00
-- url     : https://prove2.me/submissions/7734a4fe-593f-40a3-96d8-cc021ea56fbb

import Definitions.hex_51.hex_34.Def_RH1E6S03_D073_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0584 : RS5.BandZeros ((19245198111 : ℝ) / 65536) ((19250071278 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0584.s0 RH1E6S03_0584.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0584.s0 RH1E6S03_0584.rest = RH1E6S03_0584.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0584.s0 :: RH1E6S03_0584.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0584.s0.t = ((19245198111 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0584.s0]
  have e1 : RH1E6S03_0584.sL.t = ((19250071278 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0584.sL]
  rw [e0, e1] at h
  exact h

theorem band_0585 : RS5.BandZeros ((19250071278 : ℝ) / 65536) ((19254944330 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0585.s0 RH1E6S03_0585.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0585.s0 RH1E6S03_0585.rest = RH1E6S03_0585.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0585.s0 :: RH1E6S03_0585.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0585.s0.t = ((19250071278 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0585.s0]
  have e1 : RH1E6S03_0585.sL.t = ((19254944330 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0585.sL]
  rw [e0, e1] at h
  exact h

theorem part_073_0 : RS5.BandZeros ((19245198111 : ℝ) / 65536) ((19254944330 : ℝ) / 65536) 254 := by
  have g0 := band_0584
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0585
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19245198111 : ℝ) / 65536) ((19254944330 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_073_0 <;> assumption
