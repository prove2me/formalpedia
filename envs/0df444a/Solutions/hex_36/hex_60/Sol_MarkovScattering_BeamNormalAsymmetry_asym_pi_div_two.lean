-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.asym_pi_div_two
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:59:05.63507+00:00
-- url     : https://prove2.me/submissions/af386ea6-3650-4978-b110-2fa0b83270b0

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology

private theorem numer_pi_div_two (κ : ℝ) : numer κ (π / 2) = 0 := by
  unfold numer aa dd
  rw [Real.cos_pi_div_two]; norm_num

theorem solution (κ : ℝ) : asym κ (π / 2) = 0 := by
  unfold asym G; rw [numer_pi_div_two]; simp
