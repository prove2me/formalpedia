-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.right_entry_eq_negPow_fullSlidingAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:33.35397+00:00
-- url     : https://prove2.me/submissions/a13382ac-4f4c-4b15-9ffe-f5ae3345568b

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_f1.hex_ef.Thm_ColomboGeneralK2_Odd_OneFanWindow_cols_right_eq
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_35.hex_88.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingAt_eq_zero_of_mergeRank_in_slide
import Theorems.hex_69.hex_41.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_product_eq_negPow_fullSlidingAt
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rows_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.firstLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.lastLabel_val

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D)
    (hside : W.side = .right) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) (v p : Fin W.q) :
    twoFanCoefficientMatrix D (W.rows v) (W.cols p) =
      (-1 : ℝ) ^ (m - 2) * fullSlidingAt D (W.rows v) (W.rightPoints p) := by
  rw [W.cols_right_eq hside, twoFanCoefficientMatrix_right_apply]
  unfold TwoFanData.rightCoefficient
  let j : Fin m := ⟨W.c + (p : Nat), by
    have := W.cq_le
    have := p.isLt
    omega⟩
  change (if m - 1 + (D.beta j : Nat) ≤ (W.rows v : Nat) then
      Finset.univ.prod (fun h : Fin (m - 2) ↦
        D.openKnot (D.slideIndex (W.rows v) h) - D.u j) else 0) = _
  change (if m - 1 + (D.beta j : Nat) ≤ (W.rows v : Nat) then
      Finset.univ.prod (fun h : Fin (m - 2) ↦
        D.openKnot (D.slideIndex (W.rows v) h) - D.u j) else 0) =
    (-1 : ℝ) ^ (m - 2) * fullSlidingAt D (W.rows v) (D.u j)
  by_cases hmask : m - 1 + (D.beta j : Nat) ≤ (W.rows v : Nat)
  · rw [if_pos hmask, right_product_eq_negPow_fullSlidingAt]
  · simp only [if_neg hmask]
    have hdiag := hsupp p
    rw [W.cols_right_eq hside p] at hdiag
    have hdiag' : m - 1 + (D.beta j : Nat) ≤ W.rho + (p : Nat) := by
      simpa [twoFanCoefficientMatrix_intervalSupport, TwoFanData.coefficientLo,
        TwoFanData.coefficientHi, rows_val, j, Fin.le_def] using hdiag.1
    have hrow : (W.rows v : Nat) = W.rho + (v : Nat) := W.rows_val v
    have hafter : (W.rows v : Nat) ≤ m - 2 + (D.beta j : Nat) := by
      omega
    have hbefore : (D.beta j : Nat) < (W.rows v : Nat) := by
      have hpv : (v : Nat) < (p : Nat) := by omega
      have := p.isLt
      have hq' : W.q ≤ m - 1 := hq
      have hm := D.hm
      omega
    have hz := fullSlidingAt_eq_zero_of_mergeRank_in_slide D (W.rows v)
      (D.beta j) hbefore hafter
    rw [show D.u j = D.z (D.beta j) by rfl, hz]
    simp
end ColomboGeneralK2.Odd.OneFanWindow
