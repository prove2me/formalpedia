-- Prove2me | solution 1 for NRR.EMP.VariableBody.WeightBox.valContinuous_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:39:03.25614+00:00
-- url     : https://prove2.me/submissions/ee59b4f9-59df-44be-8e77-9049cce1d38f

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox

set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}
namespace NRR.EMP.VariableBody.WeightBox
theorem _root_.solution (w : WeightBox n M) :
    valContinuous n M w = (w : Fin n → ℝ) := rfl
end NRR.EMP.VariableBody.WeightBox
