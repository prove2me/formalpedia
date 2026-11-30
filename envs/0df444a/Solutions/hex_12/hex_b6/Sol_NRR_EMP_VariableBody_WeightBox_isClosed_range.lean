-- Prove2me | solution 1 for NRR.EMP.VariableBody.WeightBox.isClosed_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:20.947991+00:00
-- url     : https://prove2.me/submissions/49c26879-78e1-4c24-b9d1-0dde6f797f62

import Mathlib
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Theorems.hex_56.hex_7a.Thm_NRR_EMP_VariableBody_WeightBox_range_val

set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
open NRR.EMP.VariableBody.WeightBox
variable {n : ℕ} {M : ℝ}
namespace NRR.EMP.VariableBody.WeightBox
theorem _root_.solution :
    IsClosed (Set.range fun w : WeightBox n M => (w : Fin n → ℝ)) := by
  rw [range_val, setOf_eq_pi]
  exact isClosed_set_pi (fun _ _ => isClosed_Icc)
end NRR.EMP.VariableBody.WeightBox
