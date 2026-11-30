-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardValue_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:05.288869+00:00
-- url     : https://prove2.me/submissions/ac60fef0-cc3a-43ca-acff-69fec1097fc6

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard
import Theorems.hex_3c.hex_0e.Thm_V7_Stage6StrictDeterministic_hardValue_differentiable
import Theorems.hex_1c.hex_c3.Thm_V7_Stage6StrictDeterministic_deriv_hardValue
import Theorems.hex_f5.hex_32.Thm_V7_Stage6StrictDeterministic_hardSlope_monotone

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H : ℝ} (heps : 0 < eps) (hH : 0 < H) :
    ConvexOn ℝ Set.univ (hardValue eps H) := by
  have hderiv : Monotone (deriv (hardValue eps H)) := by
    intro x y hxy
    rw [deriv_hardValue hH, deriv_hardValue hH]
    exact hardSlope_monotone heps hH hxy
  exact hderiv.convexOn_univ_of_deriv (hardValue_differentiable hH)
end V7.Stage6StrictDeterministic
