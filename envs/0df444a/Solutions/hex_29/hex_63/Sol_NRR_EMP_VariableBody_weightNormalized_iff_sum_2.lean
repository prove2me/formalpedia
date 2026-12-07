-- Prove2me | solution 2 for NRR.EMP.VariableBody.weightNormalized_iff_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:08.494941+00:00
-- url     : https://prove2.me/submissions/6d38407c-9207-407d-9d2b-eaf2d704fec3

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
