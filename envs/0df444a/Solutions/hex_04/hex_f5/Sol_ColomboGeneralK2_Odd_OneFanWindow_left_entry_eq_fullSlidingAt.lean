-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.left_entry_eq_fullSlidingAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:35.876716+00:00
-- url     : https://prove2.me/submissions/a33df216-1aa9-4070-b050-fd00a4aadde1

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_0e.hex_5a.Thm_ColomboGeneralK2_Odd_OneFanWindow_cols_left_eq
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_35.hex_88.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingAt_eq_zero_of_mergeRank_in_slide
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
    (hside : W.side = .left) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) (v p : Fin W.q) :
    twoFanCoefficientMatrix D (W.rows v) (W.cols p) =
      fullSlidingAt D (W.rows v) (W.leftPoints p) := by
  rw [W.cols_left_eq hside, twoFanCoefficientMatrix_left_apply]
  unfold TwoFanData.leftCoefficient
  let j : Fin m := ⟨W.c + (p : Nat), by
    have := W.cq_le
    have := p.isLt
    omega⟩
  change (if (W.rows v : Nat) ≤ (D.alpha j : Nat) then
      Finset.univ.prod (fun h : Fin (m - 2) ↦
        D.s j - D.openKnot (D.slideIndex (W.rows v) h)) else 0) = _
  change (if (W.rows v : Nat) ≤ (D.alpha j : Nat) then
      Finset.univ.prod (fun h : Fin (m - 2) ↦
        D.s j - D.openKnot (D.slideIndex (W.rows v) h)) else 0) =
    fullSlidingAt D (W.rows v) (D.s j)
  by_cases hmask : (W.rows v : Nat) ≤ (D.alpha j : Nat)
  · rw [if_pos hmask]
    rfl
  · rw [if_neg hmask]
    have hdiag := hsupp p
    rw [W.cols_left_eq hside p] at hdiag
    have hdiag' : W.rho + (p : Nat) ≤ (D.alpha j : Nat) := by
      simpa [twoFanCoefficientMatrix_intervalSupport, TwoFanData.coefficientLo,
        TwoFanData.coefficientHi, rows_val, j, Fin.le_def] using hdiag.2
    have hbefore : (D.alpha j : Nat) < (W.rows v : Nat) := lt_of_not_ge hmask
    have hrow : (W.rows v : Nat) = W.rho + (v : Nat) := W.rows_val v
    have hafter : (W.rows v : Nat) ≤ m - 2 + (D.alpha j : Nat) := by
      have hpv : (p : Nat) < (v : Nat) := by omega
      have := v.isLt
      have hq' : W.q ≤ m - 1 := hq
      omega
    have hz := fullSlidingAt_eq_zero_of_mergeRank_in_slide D (W.rows v)
      (D.alpha j) hbefore hafter
    simpa [TwoFanData.s] using hz.symm
end ColomboGeneralK2.Odd.OneFanWindow
