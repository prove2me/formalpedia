-- Prove2me | solution 2 for BN.zVec_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:43.74949+00:00
-- url     : https://prove2.me/submissions/dd37762e-6cac-4e11-87e2-3e70dda05365

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
theorem solution (s t : Fin k → ℝ) (i : Fin k) :
    zVec s t i 1 = Real.sqrt (s i) * t i := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
