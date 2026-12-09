-- Prove2me | solution 1 for RH1E6S10.part_007_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:35:50.006177+00:00
-- url     : https://prove2.me/submissions/cfc167a2-6d00-45ab-b963-f09599f552d5

import Definitions.hex_5c.hex_7f.Def_RH1E6S10_D007_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0056 : RS5.BandZeros ((39576942366 : ℝ) / 65536) ((39581509332 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0056.s0 RH1E6S10_0056.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0056.s0 RH1E6S10_0056.rest = RH1E6S10_0056.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0056.s0 :: RH1E6S10_0056.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0056.s0.t = ((39576942366 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0056.s0]
  have e1 : RH1E6S10_0056.sL.t = ((39581509332 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0056.sL]
  rw [e0, e1] at h
  exact h

theorem band_0057 : RS5.BandZeros ((39581509332 : ℝ) / 65536) ((39586049336 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0057.s0 RH1E6S10_0057.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0057.s0 RH1E6S10_0057.rest = RH1E6S10_0057.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0057.s0 :: RH1E6S10_0057.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0057.s0.t = ((39581509332 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0057.s0]
  have e1 : RH1E6S10_0057.sL.t = ((39586049336 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0057.sL]
  rw [e0, e1] at h
  exact h

theorem part_007_0 : RS5.BandZeros ((39576942366 : ℝ) / 65536) ((39586049336 : ℝ) / 65536) 254 := by
  have g0 := band_0056
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0057
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39576942366 : ℝ) / 65536) ((39586049336 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_007_0 <;> assumption
