-- Prove2me | solution 1 for RH1E6S16.part_002_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T13:59:42.748595+00:00
-- url     : https://prove2.me/submissions/3aa102b3-722c-4c17-b749-2e15ad126398

import Definitions.hex_11.hex_bc.Def_RH1E6S16_D002_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0018 : RS5.BandZeros ((59061669365 : ℝ) / 65536) ((59066069073 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0018.s0 RH1E6S16_0018.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0018.s0 RH1E6S16_0018.rest = RH1E6S16_0018.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0018.s0 :: RH1E6S16_0018.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0018.s0.t = ((59061669365 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0018.s0]
  have e1 : RH1E6S16_0018.sL.t = ((59066069073 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0018.sL]
  rw [e0, e1] at h
  exact h

theorem band_0019 : RS5.BandZeros ((59066069073 : ℝ) / 65536) ((59070484897 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0019.s0 RH1E6S16_0019.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0019.s0 RH1E6S16_0019.rest = RH1E6S16_0019.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0019.s0 :: RH1E6S16_0019.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0019.s0.t = ((59066069073 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0019.s0]
  have e1 : RH1E6S16_0019.sL.t = ((59070484897 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0019.sL]
  rw [e0, e1] at h
  exact h

theorem part_002_1 : RS5.BandZeros ((59061669365 : ℝ) / 65536) ((59070484897 : ℝ) / 65536) 254 := by
  have g0 := band_0018
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0019
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59061669365 : ℝ) / 65536) ((59070484897 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_002_1 <;> assumption
