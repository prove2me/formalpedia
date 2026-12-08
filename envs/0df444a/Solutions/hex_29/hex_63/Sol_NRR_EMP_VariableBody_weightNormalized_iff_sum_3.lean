-- Prove2me | solution 3 for NRR.EMP.VariableBody.weightNormalized_iff_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:14.770497+00:00
-- url     : https://prove2.me/submissions/d940ff07-3718-44f8-8662-163ab4c076fb

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
theorem solution
    (w : Fin n → ℝ) :
    EMP.WeightNormalized w ↔ ∑ i, w i = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold EMP.WeightNormalized; first | tauto | simp_all | grind | aesop)
