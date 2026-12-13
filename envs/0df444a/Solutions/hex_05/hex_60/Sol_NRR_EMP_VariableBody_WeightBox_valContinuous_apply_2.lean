-- Prove2me | solution 2 for NRR.EMP.VariableBody.WeightBox.valContinuous_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:09.318512+00:00
-- url     : https://prove2.me/submissions/640857ec-b826-4acc-98cf-63778533eb9b

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}
theorem solution (w : WeightBox n M) :
    valContinuous n M w = (w : Fin n → ℝ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
