-- Prove2me | solution 1 for RH1E6S06.part_021_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:06:36.377441+00:00
-- url     : https://prove2.me/submissions/c2fcfeb4-07e7-4c19-9b05-d038711b0197

import Definitions.hex_ad.hex_d6.Def_RH1E6S06_D021_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0170 : RS5.BandZeros ((27017040427 : ℝ) / 65536) ((27021740495 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0170.s0 RH1E6S06_0170.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0170.s0 RH1E6S06_0170.rest = RH1E6S06_0170.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0170.s0 :: RH1E6S06_0170.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0170.s0.t = ((27017040427 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0170.s0]
  have e1 : RH1E6S06_0170.sL.t = ((27021740495 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0170.sL]
  rw [e0, e1] at h
  exact h

theorem band_0171 : RS5.BandZeros ((27021740495 : ℝ) / 65536) ((27026464573 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0171.s0 RH1E6S06_0171.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0171.s0 RH1E6S06_0171.rest = RH1E6S06_0171.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0171.s0 :: RH1E6S06_0171.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0171.s0.t = ((27021740495 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0171.s0]
  have e1 : RH1E6S06_0171.sL.t = ((27026464573 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0171.sL]
  rw [e0, e1] at h
  exact h

theorem part_021_1 : RS5.BandZeros ((27017040427 : ℝ) / 65536) ((27026464573 : ℝ) / 65536) 254 := by
  have g0 := band_0170
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0171
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27017040427 : ℝ) / 65536) ((27026464573 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_021_1 <;> assumption
