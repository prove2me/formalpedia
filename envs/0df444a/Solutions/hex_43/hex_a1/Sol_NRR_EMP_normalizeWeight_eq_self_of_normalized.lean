-- Prove2me | solution 1 for NRR.EMP.normalizeWeight_eq_self_of_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:42.787892+00:00
-- url     : https://prove2.me/submissions/473a3802-69eb-45b4-84f4-3a737d1554c6

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Theorems.hex_d7.hex_44.Thm_NRR_EMP_normalizeWeight_apply
import Theorems.hex_fb.hex_4a.Thm_NRR_EMP_weightSum_zero
attribute [local simp] NRR.EMP.normalizeWeight_apply
attribute [local simp] NRR.EMP.weightSum_zero

set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (w : Fin n → ℝ) (hw : EMP.WeightNormalized w) :
    EMP.normalizeWeight w = w := by
  have hmean : EMP.weightMean w = 0 := by
    unfold EMP.weightMean
    rw [EMP.WeightNormalized] at hw
    rw [hw, zero_div]
  funext i
  simp [EMP.normalizeWeight_apply, hmean]
end NRR.EMP
