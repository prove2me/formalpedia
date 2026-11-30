-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleWeight_reverse
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:25:07.814811+00:00
-- url     : https://prove2.me/submissions/93f4f9f3-ecbf-4318-97fe-db440070c702

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
theorem _root_.solution (n : ℕ) (η : ℝ) (x y : ZMod n) :
    cycleWeight n (-η) x y = cycleWeight n η y x := by
  have hplus : (x = y + 1) = (y = x - 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  have hminus : (x = y - 1) = (y = x + 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [cycleWeight, neg_neg, hplus, hminus, add_comm]
end
end MarkovScattering.Spacetime
