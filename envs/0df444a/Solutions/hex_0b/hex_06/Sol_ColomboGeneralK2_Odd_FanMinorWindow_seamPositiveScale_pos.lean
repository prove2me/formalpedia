-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamPositiveScale_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:04.290048+00:00
-- url     : https://prove2.me/submissions/4af6798b-7b72-4d69-9486-f97e0dba7940

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_4e.hex_79.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_left_pos
import Theorems.hex_3d.hex_44.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamRightCommon_pos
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


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hq0 : 0 < W.q)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (t : Fin W.q) :
    0 < W.seamPositiveScale hq0 t := by
  unfold seamPositiveScale
  by_cases ht : (t : Nat) < W.b
  · simp only [if_pos ht]
    have hpoint : W.seamPoints t =
        D.u ⟨W.c + (t : Nat), by
          have := W.cb_le
          omega⟩ := by
      simp [seamPoints, ht]
    rw [hpoint]
    simpa using W.seamRightCommon_pos hq0 hsupp ⟨(t : Nat), ht⟩
  · simp only [if_neg ht]
    let s : Fin W.ell := ⟨(t : Nat) - W.b, by
        have ht' := t.isLt
        have htb : W.b ≤ (t : Nat) := Nat.le_of_not_gt ht
        change (t : Nat) < W.ell + W.b at ht'
        omega⟩
    have hpoint : W.seamPoints t =
        D.s ⟨m - W.ell + (s : Nat), by
          have := W.ell_le
          have := s.isLt
          omega⟩ := by
      unfold seamPoints
      rw [dif_neg ht]
    rw [hpoint]
    exact W.seamCommon_left_pos hq0 hsupp s
end ColomboGeneralK2.Odd.FanMinorWindow
