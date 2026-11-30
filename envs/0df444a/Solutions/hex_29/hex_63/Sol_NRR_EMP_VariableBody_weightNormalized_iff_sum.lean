-- Prove2me | solution 1 for NRR.EMP.VariableBody.weightNormalized_iff_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:36:23.897449+00:00
-- url     : https://prove2.me/submissions/1c6b7262-0fc0-4799-a11a-ec52fbd95bf1

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (w : Fin n → ℝ) :
    EMP.WeightNormalized w ↔ ∑ i, w i = 0 :=
  Iff.rfl
end NRR.EMP.VariableBody
