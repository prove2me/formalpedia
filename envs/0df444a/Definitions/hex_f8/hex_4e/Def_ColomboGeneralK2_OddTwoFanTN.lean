-- Prove2me | Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
-- name    : ColomboGeneralK2_OddTwoFanTN
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:46:05.497492+00:00
-- url     : https://prove2.me/theorems/f84e255d-74f7-4bd4-914c-65d5d63a497b
-- title:
--   Odd Two Fan TN
-- statement:
--   Definitions and structural lemmas for Odd Two Fan TN, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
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
import Theorems.hex_91.hex_cd.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_q
import Theorems.hex_7c.hex_1b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_side
import Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_60.hex_30.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_q
import Theorems.hex_6a.hex_91.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_side
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_cb.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_params
import Theorems.hex_4c.hex_e0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_params
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.bl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.br_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_q
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.mid_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_q
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_side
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
attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


set_option autoImplicit true
namespace ColomboGeneralK2.Odd
noncomputable section
namespace TwoFanTN
variable {m : Nat} (D : TwoFanData m)
def leftSolidWindow (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart + k ≤ m) :
    OneFanWindow D where
  side := .left
  c := colStart
  q := k
  rho := rowStart
  cq_le := hleft
  rows_le := hrow
def rightSolidWindow (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hright : m ≤ colStart)
    (hcol : colStart + k ≤ 2 * m) : OneFanWindow D where
  side := .right
  c := colStart - m
  q := k
  rho := rowStart
  cq_le := by omega
  rows_le := hrow
def seamSolidWindow (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m) :
    FanMinorWindow D where
  ell := m - colStart
  c := 0
  b := k - (m - colStart)
  rho := rowStart
  ell_le := by omega
  cb_le := by omega
  rows_le := by omega
@[simp]
theorem leftSolidWindow_rows (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart + k ≤ m) :
    (leftSolidWindow D k rowStart colStart hrow hleft).rows =
      intervalOrderEmb rowStart hrow := by
  rfl
@[simp]
theorem rightSolidWindow_rows (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hright : m ≤ colStart)
    (hcol : colStart + k ≤ 2 * m) :
    (rightSolidWindow D k rowStart colStart hrow hright hcol).rows =
      intervalOrderEmb rowStart hrow := by
  rfl
theorem seamSolidWindow_q (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m) :
    (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).q = k := by
  simp only [seamSolidWindow, FanMinorWindow.q]
  omega
def seamSolidOrderIso (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m) :
    Fin (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).q ≃o Fin k :=
  Fin.castOrderIso (seamSolidWindow_q D k rowStart colStart hrow hleft hcross hcol)
end TwoFanTN
end
end ColomboGeneralK2.Odd


