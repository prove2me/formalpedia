-- Prove2me | solution 1 for P2M_ColomboGeneralK2_Odd_splineOn_zero_sum_eq_indicator__e160f3d8e983
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:03.802866+00:00
-- url     : https://prove2.me/submissions/f3afcbe3-3c20-4ace-98c5-22e720256ba1

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_ed.hex_80.Thm_ColomboGeneralK2_Odd_splineOn_zero_sum_eq_indicator
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ}
    (hK : Monotone K) (y : ℝ) :
    (∑ i : Fin (n - 1), splineOn K (i : Nat) 0 y) =
      if knotAt K 0 ≤ y ∧ y < knotAt K (n - 1) then 1 else 0 := by
  have hn : n - 1 + 1 = n := by
    have h1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
    omega
  let K' : Fin (n - 1 + 1) → ℝ := fun i ↦ K ⟨(i : Nat), by
    have h1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
    have : (i : Nat) < n := by omega
    exact this⟩
  have hK' : Monotone K' := by
    intro a b hab
    exact hK (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hab))
  have hsum : (∑ i : Fin (n - 1), splineOn K' (i : Nat) 0 y) =
      ∑ i : Fin (n - 1), splineOn K (i : Nat) 0 y := by
    apply Finset.sum_congr rfl
    intro i _
    rw [splineOn_zero, splineOn_zero]
    have h1 : knotAt K' (i : Nat) = knotAt K (i : Nat) := by
      unfold knotAt
      have hi : (i : Nat) < n := by
        have hlt := i.isLt
        omega
      have hi' : (i : Nat) < n - 1 + 1 := by omega
      simp [hi, hi', K']
    have h2 : knotAt K' ((i : Nat) + 1) = knotAt K ((i : Nat) + 1) := by
      unfold knotAt
      have hi : (i : Nat) + 1 < n := by
        have hlt := i.isLt
        have h1' : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
        omega
      have hi' : (i : Nat) + 1 < n - 1 + 1 := by omega
      simp [hi, hi', K']
    simp only [h1, h2]
  have hpart := splineOn_zero_sum_eq_indicator (n - 1) (K := K') hK' y
  rw [← hsum]
  rw [hpart]
  have hk0 : knotAt K' 0 = knotAt K 0 := by
    unfold knotAt
    have h0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have h0' : 0 < n - 1 + 1 := by omega
    simp [h0, h0', K']
  have hkn : knotAt K' (n - 1) = knotAt K (n - 1) := by
    unfold knotAt
    have hnm : n - 1 < n := Nat.sub_one_lt (NeZero.ne n)
    have hnm' : n - 1 < n - 1 + 1 := Nat.lt_succ_self (n - 1)
    simp [hnm, hnm', K']
  simp only [hk0, hkn]
end ColomboGeneralK2.Odd
