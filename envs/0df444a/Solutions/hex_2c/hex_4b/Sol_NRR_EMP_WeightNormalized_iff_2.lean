-- Prove2me | solution 2 for NRR.EMP.WeightNormalized_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:42.027945+00:00
-- url     : https://prove2.me/submissions/433a5013-f358-4e32-9745-6755fa6daa98

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution (w : Fin n → ℝ) :
    EMP.WeightNormalized w ↔ ∑ i, w i = 0 := by 
  first | exact Iff.rfl | rfl | simp
