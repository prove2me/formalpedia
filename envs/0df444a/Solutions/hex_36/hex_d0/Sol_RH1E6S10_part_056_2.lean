-- Prove2me | solution 1 for RH1E6S10.part_056_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:31:00.002795+00:00
-- url     : https://prove2.me/submissions/0aac148e-aab0-406e-87d6-5efbdf1380eb

import Definitions.hex_41.hex_ba.Def_RH1E6S10_D056_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0452 : RS5.BandZeros ((41378396531 : ℝ) / 65536) ((41382927973 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0452.s0 RH1E6S10_0452.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0452.s0 RH1E6S10_0452.rest = RH1E6S10_0452.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0452.s0 :: RH1E6S10_0452.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0452.s0.t = ((41378396531 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0452.s0]
  have e1 : RH1E6S10_0452.sL.t = ((41382927973 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0452.sL]
  rw [e0, e1] at h
  exact h

theorem band_0453 : RS5.BandZeros ((41382927973 : ℝ) / 65536) ((41387486185 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0453.s0 RH1E6S10_0453.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0453.s0 RH1E6S10_0453.rest = RH1E6S10_0453.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0453.s0 :: RH1E6S10_0453.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0453.s0.t = ((41382927973 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0453.s0]
  have e1 : RH1E6S10_0453.sL.t = ((41387486185 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0453.sL]
  rw [e0, e1] at h
  exact h

theorem part_056_2 : RS5.BandZeros ((41378396531 : ℝ) / 65536) ((41387486185 : ℝ) / 65536) 254 := by
  have g0 := band_0452
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0453
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41378396531 : ℝ) / 65536) ((41387486185 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_056_2 <;> assumption
