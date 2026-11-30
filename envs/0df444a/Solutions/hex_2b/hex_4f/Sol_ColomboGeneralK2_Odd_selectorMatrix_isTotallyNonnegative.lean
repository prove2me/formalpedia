-- Prove2me | solution 1 for ColomboGeneralK2.Odd.selectorMatrix_isTotallyNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:52.234611+00:00
-- url     : https://prove2.me/submissions/64061f7b-0442-476d-b30e-5e33fe360d24

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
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
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_c6.hex_2a.Thm_ColomboGeneralK2_Odd_perm_strictMono_eq_one
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_51.hex_08.Thm_ColomboGeneralK2_Odd_strictMono_fin_of_succ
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
theorem _root_.solution {r N : Nat} (p : Fin r → Fin N) (hp : StrictMono p) :
    IsTotallyNonnegative (fun i j => if j = p i then 1 else 0) := by
  intro k rows cols
  unfold matrixMinor
  rw [Matrix.det_apply']
  let A : Matrix (Fin r) (Fin N) ℝ := fun i j => if j = p i then 1 else 0
  have hA_nonzero : ∀ i j, A i j ≠ 0 → j = p i := by
    intro i j h
    unfold A at h
    by_cases hjp : j = p i
    · exact hjp
    · simp [hjp] at h
  have hsum : (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ * ∏ t : Fin k, (A.submatrix rows cols) (σ t) t) =
      ∏ t : Fin k, (A.submatrix rows cols) t t := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro σ hσ hσ1
      have hprod : ∏ t : Fin k, (A.submatrix rows cols) (σ t) t = 0 := by
        by_contra hnot
        have hne : ∀ t : Fin k, (A.submatrix rows cols) (σ t) t ≠ 0 := by
          intro t
          exact (Finset.prod_ne_zero_iff.mp hnot) t (Finset.mem_univ t)
        have hmono : StrictMono (σ : Fin k → Fin k) := by
          apply strictMono_fin_of_succ
          intro a b hb1
          have hca : A (rows (σ a)) (cols a) ≠ 0 := by
            simpa [Matrix.submatrix_apply] using hne a
          have hcb : A (rows (σ b)) (cols b) ≠ 0 := by
            simpa [Matrix.submatrix_apply] using hne b
          have hcola : cols a = p (rows (σ a)) := hA_nonzero (rows (σ a)) (cols a) hca
          have hcolb : cols b = p (rows (σ b)) := hA_nonzero (rows (σ b)) (cols b) hcb
          have hcols_lt : cols a < cols b := cols.strictMono (Fin.lt_iff_val_lt_val.mpr (by omega))
          have hp_lt : p (rows (σ a)) < p (rows (σ b)) := by
            rwa [hcola, hcolb] at hcols_lt
          have hrows_lt : rows (σ a) < rows (σ b) := by
            by_contra hnot
            have hle : rows (σ b) ≤ rows (σ a) := le_of_not_gt hnot
            have hple : p (rows (σ b)) ≤ p (rows (σ a)) := hp.monotone hle
            exact not_lt_of_ge hple hp_lt
          by_contra hnot
          have hle : σ b ≤ σ a := le_of_not_gt hnot
          have hrows_le : rows (σ b) ≤ rows (σ a) := rows.strictMono.monotone hle
          exact not_lt_of_ge hrows_le hrows_lt
        have hσ_eq := perm_strictMono_eq_one σ hmono
        exact hσ1 hσ_eq
      rw [hprod, mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ 1))
  rw [hsum]
  simp only [Matrix.submatrix_apply]
  apply Finset.prod_nonneg
  intro t _
  unfold A
  by_cases h : cols t = p (rows t) <;> simp [h]
end ColomboGeneralK2.Odd
