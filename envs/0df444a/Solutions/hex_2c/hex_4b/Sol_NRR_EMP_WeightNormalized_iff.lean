-- Prove2me | solution 1 for NRR.EMP.WeightNormalized_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:39.43339+00:00
-- url     : https://prove2.me/submissions/b6c6e5b6-74b4-4088-910f-bf8d32475e3f

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace

set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution (w : Fin n → ℝ) :
    EMP.WeightNormalized w ↔ ∑ i, w i = 0 := Iff.rfl
end NRR.EMP
