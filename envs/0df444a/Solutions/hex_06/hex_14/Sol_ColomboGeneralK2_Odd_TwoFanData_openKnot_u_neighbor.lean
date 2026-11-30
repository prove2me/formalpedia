-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.openKnot_u_neighbor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:41.307239+00:00
-- url     : https://prove2.me/submissions/ff62c0c0-33e9-49f2-9c10-c928f54c153c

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
open ColomboGeneralK2.Odd.TwoFanData
namespace ColomboGeneralK2.Odd.TwoFanData
theorem _root_.solution {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m) :
    D.openKnot (D.mergeOpenIndex (D.beta j)) <
      D.openKnot ⟨m - 1 + (D.beta j : Nat) + 1, by
        have hb := (D.beta j).isLt
        have hm' := D.hm
        omega⟩ := by
  unfold TwoFanData.mergeOpenIndex
  simp only [TwoFanData.openKnot]
  have hA : ¬(m - 1 + (D.beta j : Nat) < m - 1) := by
    have hb := (D.beta j).isLt
    omega
  have hA2 : ¬(m - 1 + (D.beta j : Nat) + 1 < m - 1) := by
    have hb := (D.beta j).isLt
    omega
  simp only [hA, hA2, dif_neg, not_false_eq_true]
  by_cases hz : m - 1 + (D.beta j : Nat) < 3 * m - 1
  · by_cases hz' : m - 1 + (D.beta j : Nat) + 1 < 3 * m - 1
    · simp only [hz, hz', dif_pos, not_false_eq_true]
      have h1 : m - 1 + (D.beta j : Nat) - (m - 1) = (D.beta j : Nat) := by omega
      have h2 : m - 1 + (D.beta j : Nat) + 1 - (m - 1) = (D.beta j : Nat) + 1 := by omega
      have hlt : (m - 1 + (D.beta j : Nat) - (m - 1)) <
          (m - 1 + (D.beta j : Nat) + 1 - (m - 1)) := by
        rw [h1, h2]
        omega
      have hltFin : (⟨m - 1 + (D.beta j : Nat) - (m - 1), by
          have hb := (D.beta j).isLt
          have hm' := D.hm
          omega⟩ : Fin (2 * m)) < ⟨m - 1 + (D.beta j : Nat) + 1 - (m - 1), by
          have hb := (D.beta j).isLt
          have hm' := D.hm
          omega⟩ := Fin.lt_iff_val_lt_val.mpr hlt
      exact D.z_strict hltFin
    · simp only [hz, hz', dif_pos, dif_neg, not_false_eq_true]
      have hsub : m - 1 + (D.beta j : Nat) - (m - 1) = (D.beta j : Nat) := by omega
      have hβ : (⟨m - 1 + (D.beta j : Nat) - (m - 1), by
        have hb := (D.beta j).isLt
        have hm' := D.hm
        omega⟩ : Fin (2 * m)) = D.beta j := Fin.ext hsub
      rw [hβ]
      exact D.lt_rightAnchor (D.beta j)
  · exfalso
    have hb := (D.beta j).isLt
    have hm' := D.hm
    omega
end ColomboGeneralK2.Odd.TwoFanData
