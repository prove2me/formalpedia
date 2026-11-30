-- Prove2me | solution 1 for NRR.EMP.WeightNormalized_normalizeWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:39.863874+00:00
-- url     : https://prove2.me/submissions/4f426912-2078-4477-8e2a-c092e393ef8e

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
    (w : Fin n → ℝ) (hn : 0 < n) :
    EMP.WeightNormalized (EMP.normalizeWeight w) := by
  unfold EMP.WeightNormalized EMP.weightSum
  simp only [EMP.normalizeWeight_apply, EMP.weightMean, EMP.weightSum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring
end NRR.EMP
