-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleEnergy_pos
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:24:32.921721+00:00
-- url     : https://prove2.me/submissions/511a5c0d-c89e-4bb8-b369-e342467ff2ec

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic

namespace MarkovScattering.Spacetime
noncomputable section
open scoped BigOperators
theorem _root_.solution (η : ℝ) : 0 < cycleEnergy η :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)
end
end MarkovScattering.Spacetime
