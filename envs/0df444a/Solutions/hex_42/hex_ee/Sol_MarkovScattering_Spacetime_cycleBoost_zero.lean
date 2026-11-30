-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleBoost_zero
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:25:57.240622+00:00
-- url     : https://prove2.me/submissions/933656f8-fb77-47d4-a1ca-a25adfaf450f

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
theorem _root_.solution (z : ℝ × ℝ) : cycleBoost 0 z = z := by
  simp [cycleBoost]
end
end MarkovScattering.Spacetime
