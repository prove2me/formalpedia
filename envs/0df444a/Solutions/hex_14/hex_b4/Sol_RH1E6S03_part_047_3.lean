-- Prove2me | solution 1 for RH1E6S03.part_047_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:59:58.126552+00:00
-- url     : https://prove2.me/submissions/a5590a41-e03d-40a6-a0a3-2a363c7b3283

import Definitions.hex_22.hex_77.Def_RH1E6S03_D047_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0382 : RS5.BandZeros ((18260365787 : ℝ) / 65536) ((18265262874 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0382.s0 RH1E6S03_0382.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0382.s0 RH1E6S03_0382.rest = RH1E6S03_0382.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0382.s0 :: RH1E6S03_0382.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0382.s0.t = ((18260365787 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0382.s0]
  have e1 : RH1E6S03_0382.sL.t = ((18265262874 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0382.sL]
  rw [e0, e1] at h
  exact h

theorem band_0383 : RS5.BandZeros ((18265262874 : ℝ) / 65536) ((18270130977 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0383.s0 RH1E6S03_0383.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0383.s0 RH1E6S03_0383.rest = RH1E6S03_0383.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0383.s0 :: RH1E6S03_0383.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0383.s0.t = ((18265262874 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0383.s0]
  have e1 : RH1E6S03_0383.sL.t = ((18270130977 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0383.sL]
  rw [e0, e1] at h
  exact h

theorem part_047_3 : RS5.BandZeros ((18260365787 : ℝ) / 65536) ((18270130977 : ℝ) / 65536) 254 := by
  have g0 := band_0382
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0383
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18260365787 : ℝ) / 65536) ((18270130977 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_047_3 <;> assumption
