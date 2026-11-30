-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.numer_pi_div_two
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:28:31.410118+00:00
-- url     : https://prove2.me/submissions/7ddb6df4-1030-4283-84ab-74ae8dc727c6

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
/-- Statement 3: the numerator vanishes at `θ = π/2`. -/
theorem _root_.solution (κ : ℝ) : numer κ (π / 2) = 0 := by
  unfold numer aa dd
  rw [Real.cos_pi_div_two]; norm_num
