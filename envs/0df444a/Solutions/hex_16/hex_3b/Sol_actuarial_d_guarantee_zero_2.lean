-- Prove2me | solution 2 for actuarial_d_guarantee_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:08.425483+00:00
-- url     : https://prove2.me/submissions/61c06092-32b1-4110-a675-9799af04bcb2

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_92.hex_58.Def_actuarial_d_guaranteeMember
import Definitions.hex_a9.hex_1b.Def_actuarial_d_alive

open ActuarialJointD
theorem solution (i t : ℕ) : guaranteeMember 0 i t = alive i t := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
