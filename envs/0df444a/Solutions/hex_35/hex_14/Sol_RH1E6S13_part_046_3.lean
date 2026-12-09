-- Prove2me | solution 1 for RH1E6S13.part_046_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T23:32:34.593266+00:00
-- url     : https://prove2.me/submissions/509fe67c-2c58-47aa-89cf-9e524c1f066f

import Definitions.hex_24.hex_bb.Def_RH1E6S13_D046_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0374 : RS5.BandZeros ((50822697241 : ℝ) / 65536) ((50827175566 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0374.s0 RH1E6S13_0374.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0374.s0 RH1E6S13_0374.rest = RH1E6S13_0374.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0374.s0 :: RH1E6S13_0374.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0374.s0.t = ((50822697241 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0374.s0]
  have e1 : RH1E6S13_0374.sL.t = ((50827175566 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0374.sL]
  rw [e0, e1] at h
  exact h

theorem band_0375 : RS5.BandZeros ((50827175566 : ℝ) / 65536) ((50831627515 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0375.s0 RH1E6S13_0375.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0375.s0 RH1E6S13_0375.rest = RH1E6S13_0375.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0375.s0 :: RH1E6S13_0375.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0375.s0.t = ((50827175566 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0375.s0]
  have e1 : RH1E6S13_0375.sL.t = ((50831627515 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0375.sL]
  rw [e0, e1] at h
  exact h

theorem part_046_3 : RS5.BandZeros ((50822697241 : ℝ) / 65536) ((50831627515 : ℝ) / 65536) 254 := by
  have g0 := band_0374
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0375
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50822697241 : ℝ) / 65536) ((50831627515 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_046_3 <;> assumption
