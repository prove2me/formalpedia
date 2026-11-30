-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.leftFull_minor_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:31.379297+00:00
-- url     : https://prove2.me/submissions/5f405555-5a53-4667-bc30-e2523c87300c

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Theorems.hex_7c.hex_1b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_side
import Theorems.hex_6a.hex_91.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_side
import Theorems.hex_91.hex_cd.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_q
import Theorems.hex_60.hex_30.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_q
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_c8.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_bl_params
import Theorems.hex_25.hex_69.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_params
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_cb.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_params
import Theorems.hex_4c.hex_e0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_params
import Theorems.hex_0e.hex_5a.Thm_ColomboGeneralK2_Odd_OneFanWindow_cols_left_eq
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_50.hex_c5.Thm_ColomboGeneralK2_Odd_OneFanWindow_leftFullCofactor_diagonalSupported
import Theorems.hex_f1.hex_bb.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_minor_pos_of_small
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_d9.hex_c0.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_zero
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.bl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.br_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.mid_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tr_params
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.firstLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.lastLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rootAt_eq_openKnot
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rows_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_side
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_q
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_q

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (D : TwoFanData m) :
    0 < (leftFullWindow D).minor := by
  have hm := D.hm
  let W := leftFullWindow D
  let C := leftFullCofactorWindow D
  let n := C.q
  have hmn : n + 1 = W.q := by
    dsimp only [n, W, C, leftFullWindow, leftFullCofactorWindow]
    omega
  let e : Fin (n + 1) ≃ Fin W.q := finCongr hmn
  let A := (twoFanCoefficientMatrix D).submatrix W.rows W.cols
  let B := A.submatrix e e
  have hcofactor : B.submatrix Fin.succ Fin.succ =
      (twoFanCoefficientMatrix D).submatrix C.rows C.cols := by
    ext i j
    change twoFanCoefficientMatrix D (W.rows (e (Fin.succ i)))
        (W.cols (e (Fin.succ j))) =
      twoFanCoefficientMatrix D (C.rows i) (C.cols j)
    have hr : W.rows (e (Fin.succ i)) = C.rows i := by
      apply Fin.ext
      rw [W.rows_val, C.rows_val]
      change 0 + ((i : Nat) + 1) = 1 + (i : Nat)
      omega
    have hc : W.cols (e (Fin.succ j)) = C.cols j := by
      rw [W.cols_left_eq (by rfl), C.cols_left_eq (by rfl)]
      apply congrArg (twoFanColumnEquiv m)
      apply congrArg Sum.inl
      apply Fin.ext
      change 0 + ((j : Nat) + 1) = 1 + (j : Nat)
      omega
    rw [hr, hc]
  have hpivot : 0 < B 0 0 := by
    change 0 < twoFanCoefficientMatrix D
      ((leftFullWindow D).rows (e 0)) ((leftFullWindow D).cols (e 0))
    rw [(leftFullWindow D).cols_left_eq (by rfl)]
    simp only [leftFullWindow, Nat.zero_add]
    apply twoFanCoefficientMatrix_left_pos
    have ha0 : (D.alpha ⟨0, by omega⟩ : Nat) = 0 := by
      simpa using congrArg Fin.val D.alpha_zero
    have he0 : (e 0 : Nat) = 0 := by simp [e]
    simp only [he0, ha0]
    rfl
  have hoff : ∀ i : Fin (n + 1), i ≠ 0 → B i 0 = 0 := by
    intro i hi
    change twoFanCoefficientMatrix D
      ((leftFullWindow D).rows (e i)) ((leftFullWindow D).cols (e 0)) = 0
    rw [(leftFullWindow D).cols_left_eq (by rfl)]
    simp only [leftFullWindow, Nat.zero_add]
    apply twoFanCoefficientMatrix_left_zero
    have hi0 : 0 < (i : Nat) := by
      exact Fin.pos_iff_ne_zero.mpr hi
    have ha0 : (D.alpha ⟨0, by omega⟩ : Nat) = 0 := by
      simpa using congrArg Fin.val D.alpha_zero
    have he0 : (e 0 : Nat) = 0 := by simp [e]
    have hei : (e i : Nat) = (i : Nat) := by simp [e]
    simp only [he0, ha0]
    have hrow := (leftFullWindow D).rows_val (e i)
    change (((leftFullWindow D).rows (e i) : Fin (3 * m - 1)) : Nat) =
      0 + (e i : Nat) at hrow
    change 0 < (((leftFullWindow D).rows (e i) : Fin (3 * m - 1)) : Nat)
    rw [hrow, hei]
    simpa using hi0
  have hcofactor_pos : 0 < C.minor := by
    apply C.left_minor_pos_of_small (by rfl)
    · change 0 < m - 1
      omega
    · rfl
    · exact leftFullCofactor_diagonalSupported D
  have hdet : W.minor = B.det := by
    unfold minor matrixMinor
    change A.det = B.det
    exact (Matrix.det_submatrix_equiv_self e A).symm
  rw [hdet, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul]
    change 0 < B 0 0 * (B.submatrix Fin.succ Fin.succ).det
    rw [hcofactor]
    exact mul_pos hpivot hcofactor_pos
  · intro i _ hi
    simp [hoff i hi]
  · simp
end ColomboGeneralK2.Odd.OneFanWindow
