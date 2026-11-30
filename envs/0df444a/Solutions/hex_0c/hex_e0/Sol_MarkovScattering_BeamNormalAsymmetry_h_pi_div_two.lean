-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.h_pi_div_two
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:37:04.923961+00:00
-- url     : https://prove2.me/submissions/0cc0d309-64c4-41ee-9407-d24af2d323c0

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology

theorem solution : h (π / 2) = 0 := by
  unfold h
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have h1 : Real.tan (π / 2 / 2) = 1 := by
    have : π / 2 / 2 = π / 4 := by ring
    rw [this, Real.tan_pi_div_four]
  rw [h1]; simp
