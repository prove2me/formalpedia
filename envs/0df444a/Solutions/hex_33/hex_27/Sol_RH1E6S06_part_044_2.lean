-- Prove2me | solution 1 for RH1E6S06.part_044_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:07:05.785786+00:00
-- url     : https://prove2.me/submissions/400cc3b5-d594-42e0-ab42-26efbd587f90

import Definitions.hex_f8.hex_ec.Def_RH1E6S06_D044_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0356 : RS5.BandZeros ((27892726451 : ℝ) / 65536) ((27897450908 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0356.s0 RH1E6S06_0356.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0356.s0 RH1E6S06_0356.rest = RH1E6S06_0356.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0356.s0 :: RH1E6S06_0356.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0356.s0.t = ((27892726451 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0356.s0]
  have e1 : RH1E6S06_0356.sL.t = ((27897450908 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0356.sL]
  rw [e0, e1] at h
  exact h

theorem band_0357 : RS5.BandZeros ((27897450908 : ℝ) / 65536) ((27902142714 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0357.s0 RH1E6S06_0357.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0357.s0 RH1E6S06_0357.rest = RH1E6S06_0357.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0357.s0 :: RH1E6S06_0357.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0357.s0.t = ((27897450908 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0357.s0]
  have e1 : RH1E6S06_0357.sL.t = ((27902142714 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0357.sL]
  rw [e0, e1] at h
  exact h

theorem part_044_2 : RS5.BandZeros ((27892726451 : ℝ) / 65536) ((27902142714 : ℝ) / 65536) 254 := by
  have g0 := band_0356
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0357
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27892726451 : ℝ) / 65536) ((27902142714 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_044_2 <;> assumption
