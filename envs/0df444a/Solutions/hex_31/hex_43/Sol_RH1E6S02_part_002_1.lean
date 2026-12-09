-- Prove2me | solution 1 for RH1E6S02.part_002_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:13:03.766273+00:00
-- url     : https://prove2.me/submissions/81fff881-5d2f-4602-8655-28ec173c1b91

import Definitions.hex_0b.hex_58.Def_RH1E6S02_D002_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0018 : RS5.BandZeros ((13197976469 : ℝ) / 65536) ((13202999474 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0018.s0 RH1E6S02_0018.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0018.s0 RH1E6S02_0018.rest = RH1E6S02_0018.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0018.s0 :: RH1E6S02_0018.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0018.s0.t = ((13197976469 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0018.s0]
  have e1 : RH1E6S02_0018.sL.t = ((13202999474 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0018.sL]
  rw [e0, e1] at h
  exact h

theorem band_0019 : RS5.BandZeros ((13202999474 : ℝ) / 65536) ((13208051771 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0019.s0 RH1E6S02_0019.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0019.s0 RH1E6S02_0019.rest = RH1E6S02_0019.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0019.s0 :: RH1E6S02_0019.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0019.s0.t = ((13202999474 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0019.s0]
  have e1 : RH1E6S02_0019.sL.t = ((13208051771 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0019.sL]
  rw [e0, e1] at h
  exact h

theorem part_002_1 : RS5.BandZeros ((13197976469 : ℝ) / 65536) ((13208051771 : ℝ) / 65536) 254 := by
  have g0 := band_0018
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0019
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13197976469 : ℝ) / 65536) ((13208051771 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_002_1 <;> assumption
