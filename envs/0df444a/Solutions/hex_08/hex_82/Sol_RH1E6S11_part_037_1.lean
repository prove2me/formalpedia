-- Prove2me | solution 1 for RH1E6S11.part_037_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:45:13.669255+00:00
-- url     : https://prove2.me/submissions/a78c94b8-3fa6-40a1-943c-98f7e3c34bf7

import Definitions.hex_6d.hex_eb.Def_RH1E6S11_D037_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0298 : RS5.BandZeros ((43946213094 : ℝ) / 65536) ((43950729864 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0298.s0 RH1E6S11_0298.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0298.s0 RH1E6S11_0298.rest = RH1E6S11_0298.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0298.s0 :: RH1E6S11_0298.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0298.s0.t = ((43946213094 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0298.s0]
  have e1 : RH1E6S11_0298.sL.t = ((43950729864 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0298.sL]
  rw [e0, e1] at h
  exact h

theorem band_0299 : RS5.BandZeros ((43950729864 : ℝ) / 65536) ((43955237704 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0299.s0 RH1E6S11_0299.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0299.s0 RH1E6S11_0299.rest = RH1E6S11_0299.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0299.s0 :: RH1E6S11_0299.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0299.s0.t = ((43950729864 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0299.s0]
  have e1 : RH1E6S11_0299.sL.t = ((43955237704 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0299.sL]
  rw [e0, e1] at h
  exact h

theorem part_037_1 : RS5.BandZeros ((43946213094 : ℝ) / 65536) ((43955237704 : ℝ) / 65536) 254 := by
  have g0 := band_0298
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0299
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43946213094 : ℝ) / 65536) ((43955237704 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_037_1 <;> assumption
