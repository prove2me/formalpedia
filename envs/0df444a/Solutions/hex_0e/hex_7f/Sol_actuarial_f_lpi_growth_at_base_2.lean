-- Prove2me | solution 2 for actuarial_f_lpi_growth_at_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:34.256478+00:00
-- url     : https://prove2.me/submissions/688d35f7-7c33-4a93-bfa4-c9de68bec614

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_21.hex_26.Def_actuarial_f_lpiGrowth

open ActuarialUnderpinsF
theorem solution (floor cap : ℝ)
    (inflation : ℕ → ℝ) : lpiGrowth floor cap inflation 0 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
