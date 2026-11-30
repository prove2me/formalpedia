-- Prove2me | solution 1 for ColomboGeneralK2.Odd.boehm_E2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:32.001084+00:00
-- url     : https://prove2.me/submissions/0e85b057-908e-4d33-b60c-ae379b99fc17

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Theorems.hex_9b.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_ge_of_le
import Theorems.hex_d1.hex_59.Thm_ColomboGeneralK2_Odd_insertPos_lt_of_lt
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_a6.hex_78.Thm_ColomboGeneralK2_Odd_aCoeff_of_lt
import Theorems.hex_57.hex_e8.Thm_ColomboGeneralK2_Odd_aCoeff_of_ge
import Theorems.hex_b5.hex_a2.Thm_ColomboGeneralK2_Odd_bCoeff_of_lt
import Theorems.hex_9e.hex_23.Thm_ColomboGeneralK2_Odd_bCoeff_of_ge
import Theorems.hex_bb.hex_0c.Thm_ColomboGeneralK2_Odd_aCoeff_of_band
import Theorems.hex_ca.hex_af.Thm_ColomboGeneralK2_Odd_bCoeff_of_band
import Theorems.hex_72.hex_dc.Thm_ColomboGeneralK2_Odd_wRK_insertKnot_id
import Theorems.hex_76.hex_5f.Thm_ColomboGeneralK2_Odd_wLK_insertKnot_shift
import Theorems.hex_14.hex_ef.Thm_ColomboGeneralK2_Odd_wLK_eq_ratio
import Theorems.hex_5e.hex_cf.Thm_ColomboGeneralK2_Odd_wRK_eq_ratio
import Theorems.hex_6b.hex_c8.Thm_ColomboGeneralK2_Odd_boehm_E2_algA
import Theorems.hex_36.hex_80.Thm_ColomboGeneralK2_Odd_boehm_E2_algB
import Theorems.hex_13.hex_c0.Thm_ColomboGeneralK2_Odd_boehm_E2_algC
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
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_b9.hex_1a.Thm_ColomboGeneralK2_Odd_knotAt_mono
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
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
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ)
    (i k : Nat) (x : ℝ) (hbound : i + k + 3 ≤ n) :
    wLK K i k x * bCoeff K τ i k + wRK K i k x * aCoeff K τ (i + 1) k =
      aCoeff K τ i (k + 1) * wRK (insertKnot K τ) i k x +
        bCoeff K τ i (k + 1) * wLK (insertKnot K τ) (i + 1) k x := by
  by_cases h_id : i + k + 2 < insertPos K τ
  · have hb : bCoeff K τ i k = 0 := bCoeff_of_lt K τ i k (by omega)
    have ha : aCoeff K τ (i + 1) k = 1 := aCoeff_of_lt K τ (i + 1) k (by omega)
    have ha1 : aCoeff K τ i (k + 1) = 1 := aCoeff_of_lt K τ i (k + 1) h_id
    have hb1 : bCoeff K τ i (k + 1) = 0 := bCoeff_of_lt K τ i (k + 1) h_id
    rw [hb, ha, ha1, hb1]
    ring
    exact wRK_insertKnot_id K τ x h_id
  · by_cases h_sh : insertPos K τ ≤ i
    · have hb : bCoeff K τ i k = 1 := bCoeff_of_ge K τ i k h_sh
      have ha : aCoeff K τ (i + 1) k = 0 := aCoeff_of_ge K τ (i + 1) k (by omega)
      have ha1 : aCoeff K τ i (k + 1) = 0 := aCoeff_of_ge K τ i (k + 1) h_sh
      have hb1 : bCoeff K τ i (k + 1) = 1 := bCoeff_of_ge K τ i (k + 1) h_sh
      rw [hb, ha, ha1, hb1, mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add]
      exact wLK_insertKnot_shift K τ x h_sh (le_trans (by omega : i + k + 2 ≤ i + k + 3) hbound)
    · have hlt : i < insertPos K τ := by omega
      by_cases hA : i + k + 1 < insertPos K τ
      · -- band A: i = p - k - 2
        have hidx : i + k + 2 = insertPos K τ := by omega
        have hb : bCoeff K τ i k = 0 := bCoeff_of_lt K τ i k hA
        have ha : aCoeff K τ (i + 1) k = 1 := by
          have hnot : ¬ (i + 1) + k + 1 < insertPos K τ := by omega
          have hlt1 : i + 1 < insertPos K τ := by omega
          rw [aCoeff_of_band K τ (i + 1) k hnot hlt1]
          rw [show (i + 1) + k + 1 = insertPos K τ by omega, knotAt_insertKnot_eq]
          have hin : i + 1 < n := by omega
          have hKi1_lt : knotAt K (i + 1) < τ := by
            rw [knotAt_lt K (i + 1) hin]
            exact insertPos_lt_of_lt hK τ (i := ⟨i + 1, hin⟩) (by omega)
          exact div_self (sub_ne_zero.mpr (ne_of_gt hKi1_lt))
        have ha1 : aCoeff K τ i (k + 1) = 1 := by
          have hnot : ¬ i + k + 2 < insertPos K τ := by omega
          rw [aCoeff_of_band K τ i (k + 1) hnot hlt]
          rw [show i + (k + 1) + 1 = insertPos K τ by omega, knotAt_insertKnot_eq]
          have hin : i < n := by omega
          have hKi_lt : knotAt K i < τ := by
            rw [knotAt_lt K i hin]
            exact insertPos_lt_of_lt hK τ (i := ⟨i, hin⟩) hlt
          exact div_self (sub_ne_zero.mpr (ne_of_gt hKi_lt))
        rw [hb, ha, ha1, mul_zero, mul_one, one_mul, zero_add]
        have hnot1 : ¬ i + k + 2 < insertPos K τ := by omega
        rw [bCoeff_of_band K τ i (k + 1) hnot1 hlt]
        rw [show i + (k + 1) + 2 = i + k + 3 by omega]
        have hg : insertPos K τ < i + k + 3 := by omega
        have hgt := knotAt_insertKnot_gt K τ hg (by omega)
        have hidx3 : (i + k + 3) - 1 = i + k + 2 := by omega
        rw [hidx3] at hgt
        rw [hgt]
        rw [wRK_eq_ratio K i k x, wRK_eq_ratio (insertKnot K τ) i k x, wLK_eq_ratio (insertKnot K τ) (i + 1) k x]
        rw [knotAt_insertKnot_lt K τ (by omega : i + 1 < insertPos K τ)]
        rw [show (i + 1) + k + 1 = i + k + 2 by omega]
        have hKp2 : knotAt (insertKnot K τ) (i + k + 2) = τ := by rw [hidx, knotAt_insertKnot_eq]
        rw [hKp2]
        have hin1 : i + 1 < n := by omega
        have hKi1_lt : knotAt K (i + 1) < τ := by
          rw [knotAt_lt K (i + 1) hin1]
          exact insertPos_lt_of_lt hK τ (i := ⟨i + 1, hin1⟩) (lt_of_le_of_lt (by omega : i + 1 ≤ i + k + 1) hA)
        have hin2 : i + k + 2 < n := by omega
        have htau_le2 : τ ≤ knotAt K (i + k + 2) := by
          rw [knotAt_lt K (i + k + 2) hin2]
          exact insertPos_ge_of_le hK τ (i := ⟨i + k + 2, hin2⟩) (le_of_eq hidx.symm)
        have d1 : knotAt K (i + k + 2) - knotAt K (i + 1) ≠ 0 :=
          ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hKi1_lt htau_le2))
        have d2 : τ - knotAt K (i + 1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hKi1_lt)
        exact boehm_E2_algA (knotAt K (i + k + 2)) (knotAt K (i + 1)) τ x d1 d2
      · by_cases hC : insertPos K τ ≤ i + 1
        · -- band C: i = p - 1
          have hip : i + 1 = insertPos K τ := by omega
          have hnotA : ¬ i + k + 1 < insertPos K τ := by omega
          have hnot1 : ¬ i + k + 2 < insertPos K τ := by omega
          have ha : aCoeff K τ (i + 1) k = 0 := aCoeff_of_ge K τ (i + 1) k (by omega)
          have hKi1p : knotAt (insertKnot K τ) (i + 1) = τ := by rw [hip, knotAt_insertKnot_eq]
          by_cases hz : knotAt K (i + k + 1) = τ
          · -- degenerate
            have hKi1 : knotAt K (i + 1) = τ := by
              have hle : knotAt K (i + 1) ≤ τ := by
                have hmono := knotAt_mono hK (show i + 1 ≤ i + k + 1 by omega)
                simpa [hz] using hmono
              have hge : τ ≤ knotAt K (i + 1) := by
                have hin : i + 1 < n := by omega
                rw [knotAt_lt K (i + 1) hin]
                exact insertPos_ge_of_le hK τ (i := ⟨i + 1, hin⟩) (le_of_eq hip.symm)
              exact le_antisymm hle hge
            have hb : bCoeff K τ i k = 0 := by
              rw [bCoeff_of_band K τ i k hnotA hlt]
              have hg : insertPos K τ < i + k + 2 := by omega
              have hgt := knotAt_insertKnot_gt K τ hg (by omega)
              have hidx : (i + k + 2) - 1 = i + k + 1 := by omega
              rw [hidx] at hgt
              rw [hgt, hKi1p, hz]
              simp
            have ha1 : aCoeff K τ i (k + 1) = 1 := by
              rw [aCoeff_of_band K τ i (k + 1) hnot1 hlt]
              rw [show i + (k + 1) + 1 = i + k + 2 by omega]
              have hg : insertPos K τ < i + k + 2 := by omega
              have hgt := knotAt_insertKnot_gt K τ hg (by omega)
              have hidx : (i + k + 2) - 1 = i + k + 1 := by omega
              rw [hidx] at hgt
              rw [hgt, hz]
              have hin : i < n := by omega
              have hKi_lt : knotAt K i < τ := by
                rw [knotAt_lt K i hin]
                exact insertPos_lt_of_lt hK τ (i := ⟨i, hin⟩) hlt
              exact div_self (sub_ne_zero.mpr (ne_of_gt hKi_lt))
            have hwRK' : wRK (insertKnot K τ) i k x = 0 := by
              rw [wRK_eq_ratio]
              have hg : insertPos K τ < i + k + 2 := by omega
              have hgt := knotAt_insertKnot_gt K τ hg (by omega)
              have hidx : (i + k + 2) - 1 = i + k + 1 := by omega
              rw [hidx] at hgt
              rw [hgt, hKi1p, hz]
              simp
            have hwLK' : wLK (insertKnot K τ) (i + 1) k x = 0 := by
              rw [wLK_eq_ratio]
              rw [hKi1p]
              rw [show (i + 1) + k + 1 = i + k + 2 by omega]
              have hg : insertPos K τ < i + k + 2 := by omega
              have hgt := knotAt_insertKnot_gt K τ hg (by omega)
              have hidx : (i + k + 2) - 1 = i + k + 1 := by omega
              rw [hidx] at hgt
              rw [hgt, hz]
              simp
            rw [ha, hb, ha1, hwRK', hwLK']
            ring
          · -- nondegenerate
            rw [ha, mul_zero, add_zero]
            rw [wLK_eq_ratio K i k x, bCoeff_of_band K τ i k hnotA hlt,
              aCoeff_of_band K τ i (k + 1) hnot1 hlt, bCoeff_of_band K τ i (k + 1) hnot1 hlt,
              wRK_eq_ratio (insertKnot K τ) i k x, wLK_eq_ratio (insertKnot K τ) (i + 1) k x]
            rw [show i + (k + 1) + 1 = i + k + 2 by omega,
              show i + (k + 1) + 2 = i + k + 3 by omega,
              show (i + 1) + k + 1 = i + k + 2 by omega]
            rw [hKi1p]
            have hg2 : insertPos K τ < i + k + 2 := by omega
            have hgt2 := knotAt_insertKnot_gt K τ hg2 (by omega)
            have hidx2 : (i + k + 2) - 1 = i + k + 1 := by omega
            rw [hidx2] at hgt2
            have hg3 : insertPos K τ < i + k + 3 := by omega
            have hgt3 := knotAt_insertKnot_gt K τ hg3 (by omega)
            have hidx3 : (i + k + 3) - 1 = i + k + 2 := by omega
            rw [hidx3] at hgt3
            rw [hgt2, hgt3]
            have hin : i < n := by omega
            have hKi_lt : knotAt K i < τ := by
              rw [knotAt_lt K i hin]
              exact insertPos_lt_of_lt hK τ (i := ⟨i, hin⟩) hlt
            have hik1n : i + k + 1 < n := by omega
            have htau_le1 : τ ≤ knotAt K (i + k + 1) := by
              rw [knotAt_lt K (i + k + 1) hik1n]
              exact insertPos_ge_of_le hK τ (i := ⟨i + k + 1, hik1n⟩) (le_of_not_gt hnotA)
            have htau_lt1 : τ < knotAt K (i + k + 1) :=
              lt_of_le_of_ne htau_le1 (by intro h; exact hz h.symm)
            have htau_lt2 : τ < knotAt K (i + k + 2) :=
              lt_of_lt_of_le htau_lt1 (knotAt_mono hK (show i + k + 1 ≤ i + k + 2 by omega))
            have d1 : knotAt K (i + k + 1) - knotAt K i ≠ 0 :=
              ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hKi_lt htau_le1))
            have d2 : knotAt K (i + k + 1) - τ ≠ 0 := sub_ne_zero.mpr (ne_of_gt htau_lt1)
            rw [div_self (sub_ne_zero.mpr (ne_of_gt htau_lt1)), div_self (sub_ne_zero.mpr (ne_of_gt htau_lt2)), mul_one, one_mul]
            exact boehm_E2_algC (knotAt K i) (knotAt K (i + k + 1)) τ x d1 d2
        · -- band B: p ≤ i + k + 1, i + 1 < p
          have h_ip : i + 1 < insertPos K τ := by omega
          have hnotA : ¬ i + k + 1 < insertPos K τ := by omega
          have hnot1 : ¬ i + k + 2 < insertPos K τ := by omega
          have hnotip : ¬ (i + 1) + k + 1 < insertPos K τ := by omega
          rw [wLK_eq_ratio K i k x, wRK_eq_ratio K i k x,
            bCoeff_of_band K τ i k hnotA hlt, aCoeff_of_band K τ (i + 1) k hnotip h_ip,
            aCoeff_of_band K τ i (k + 1) hnot1 hlt, bCoeff_of_band K τ i (k + 1) hnot1 hlt,
            wRK_eq_ratio (insertKnot K τ) i k x, wLK_eq_ratio (insertKnot K τ) (i + 1) k x]
          rw [show i + (k + 1) + 1 = i + k + 2 by omega,
            show i + (k + 1) + 2 = i + k + 3 by omega,
            show (i + 1) + k + 1 = i + k + 2 by omega]
          rw [knotAt_insertKnot_lt K τ h_ip]
          have hg2 : insertPos K τ < i + k + 2 := by omega
          have hgt2 := knotAt_insertKnot_gt K τ hg2 (by omega)
          have hidx2 : (i + k + 2) - 1 = i + k + 1 := by omega
          rw [hidx2] at hgt2
          have hg3 : insertPos K τ < i + k + 3 := by omega
          have hgt3 := knotAt_insertKnot_gt K τ hg3 (by omega)
          have hidx3 : (i + k + 3) - 1 = i + k + 2 := by omega
          rw [hidx3] at hgt3
          rw [hgt2, hgt3]
          have hin : i < n := by omega
          have hKi_lt : knotAt K i < τ := by
            rw [knotAt_lt K i hin]
            exact insertPos_lt_of_lt hK τ (i := ⟨i, hin⟩) hlt
          have hin1 : i + 1 < n := by omega
          have hKi1_lt : knotAt K (i + 1) < τ := by
            rw [knotAt_lt K (i + 1) hin1]
            exact insertPos_lt_of_lt hK τ (i := ⟨i + 1, hin1⟩) h_ip
          have hik1n : i + k + 1 < n := by omega
          have htau_le1 : τ ≤ knotAt K (i + k + 1) := by
            rw [knotAt_lt K (i + k + 1) hik1n]
            exact insertPos_ge_of_le hK τ (i := ⟨i + k + 1, hik1n⟩) (le_of_not_gt hnotA)
          have hik2n : i + k + 2 < n := by omega
          have htau_le2 : τ ≤ knotAt K (i + k + 2) := by
            rw [knotAt_lt K (i + k + 2) hik2n]
            exact insertPos_ge_of_le hK τ (i := ⟨i + k + 2, hik2n⟩) (le_of_not_gt hnot1)
          have d1 : knotAt K (i + k + 1) - knotAt K i ≠ 0 :=
            ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hKi_lt htau_le1))
          have d2 : knotAt K (i + k + 1) - knotAt K (i + 1) ≠ 0 :=
            ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hKi1_lt htau_le1))
          have d3 : knotAt K (i + k + 2) - knotAt K (i + 1) ≠ 0 :=
            ne_of_gt (sub_pos.mpr (lt_of_lt_of_le hKi1_lt htau_le2))
          exact boehm_E2_algB (knotAt K i) (knotAt K (i + 1)) (knotAt K (i + k + 1))
            (knotAt K (i + k + 2)) τ x d1 d2 d3
end ColomboGeneralK2.Odd
