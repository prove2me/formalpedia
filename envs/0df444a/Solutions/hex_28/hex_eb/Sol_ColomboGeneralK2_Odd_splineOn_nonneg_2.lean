-- Prove2me | solution 2 for ColomboGeneralK2.Odd.splineOn_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:07.790044+00:00
-- url     : https://prove2.me/submissions/ebc5c825-1cac-43fd-82d9-0b1e183b7274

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
import Theorems.hex_b9.hex_1a.Thm_ColomboGeneralK2_Odd_knotAt_mono
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_43.hex_71.Thm_ColomboGeneralK2_Odd_splineOn_support
import Theorems.hex_59.hex_7b.Thm_ColomboGeneralK2_Odd_splineOn_eq_zero_of_flat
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
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (i k : Nat) (y : ℝ) : 0 ≤ splineOn K i k y := by
  induction k generalizing i with
  | zero =>
      rw [splineOn_zero]
      by_cases h : knotAt K i ≤ y ∧ y < knotAt K (i + 1) <;> simp [h]
  | succ k ih =>
      rw [splineOn_succ]
      apply add_nonneg
      · by_cases hN : splineOn K i k y = 0
        · rw [hN, mul_zero]
        · have hs := splineOn_support hK i k y hN
          have hden_pos : 0 < knotAt K (i + k + 1) - knotAt K i := by
            apply sub_pos.mpr
            apply lt_of_le_of_ne ((knotAt_mono hK) (show i ≤ i + k + 1 by omega))
            intro hflat
            have hN' : splineOn K i k y ≠ 0 := hN
            rw [splineOn_eq_zero_of_flat hK i k y hflat] at hN'
            contradiction
          have hwL' : 0 ≤ wLK K i k y := by
            unfold wLK
            by_cases hz : knotAt K (i + k + 1) - knotAt K i = 0
            · simp [hz]
            · simp [hz]
              exact div_nonneg (sub_nonneg.mpr hs.1) hden_pos.le
          exact mul_nonneg hwL' (ih i)
      · by_cases hN : splineOn K (i + 1) k y = 0
        · rw [hN, mul_zero]
        · have hs := splineOn_support hK (i + 1) k y hN
          have hden_pos : 0 < knotAt K (i + k + 2) - knotAt K (i + 1) := by
            apply sub_pos.mpr
            apply lt_of_le_of_ne ((knotAt_mono hK) (show i + 1 ≤ i + k + 2 by omega))
            intro hflat
            have hN' : splineOn K (i + 1) k y ≠ 0 := hN
            rw [splineOn_eq_zero_of_flat hK (i + 1) k y
              (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hflat)] at hN'
            contradiction
          have hwR' : 0 ≤ wRK K i k y := by
            unfold wRK
            by_cases hz : knotAt K (i + k + 2) - knotAt K (i + 1) = 0
            · simp [hz]
            · simp [hz]
              exact div_nonneg
                (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                  sub_nonneg.mpr hs.2.le) hden_pos.le
          exact mul_nonneg hwR' (ih (i + 1))
end ColomboGeneralK2.Odd
