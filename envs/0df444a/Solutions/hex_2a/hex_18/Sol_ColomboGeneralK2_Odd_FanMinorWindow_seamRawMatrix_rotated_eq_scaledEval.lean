-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamRawMatrix_rotated_eq_scaledEval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:09.785967+00:00
-- url     : https://prove2.me/submissions/3407f526-8351-4260-98eb-50ee341e6497

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_64.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamSliding_eq_common_mul_slidingRoot
import Theorems.hex_8d.hex_3c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_raw_left_entry_eq_seamSliding
import Theorems.hex_c7.hex_7e.Thm_ColomboGeneralK2_Odd_FanMinorWindow_raw_right_entry_eq_seamSliding
import Theorems.hex_2a.hex_b0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamBlockRotate_right
import Theorems.hex_0b.hex_ef.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamBlockRotate_left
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
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    W.seamRawMatrix.submatrix id W.seamBlockRotate =
      Matrix.of (fun v t ↦ W.seamColumnScale (by unfold q; omega) t *
        OddSlidingRootBasis.evalMatrix W.q W.seamA W.seamB W.seamPoints v t) := by
  have hq0 : 0 < W.q := by unfold q; omega
  ext v t
  simp only [Matrix.submatrix_apply, id_eq, seamRawMatrix, Matrix.of_apply]
  by_cases ht : (t : Nat) < W.b
  · rw [W.seamBlockRotate_right hq0 t ht]
    let r : Fin W.b := ⟨(t : Nat), ht⟩
    rw [W.raw_right_entry_eq_seamSliding hq hsupp v r]
    have hpoint : D.u ⟨W.c + (r : Nat), by
        have := W.cb_le
        have := r.isLt
        omega⟩ = W.seamPoints t := by
      unfold seamPoints
      rw [dif_pos ht]
    rw [W.seamSliding_eq_common_mul_slidingRoot hq0 hq]
    rw [hpoint]
    unfold seamColumnScale OddSlidingRootBasis.evalMatrix
    simp only [if_pos ht, Matrix.of_apply]
    ring
  · have htb : W.b ≤ (t : Nat) := Nat.le_of_not_gt ht
    rw [W.seamBlockRotate_left hq0 t htb]
    let l : Fin W.ell := ⟨(t : Nat) - W.b, by
      have ht' := t.isLt
      change (t : Nat) < W.ell + W.b at ht'
      omega⟩
    rw [W.raw_left_entry_eq_seamSliding hq hsupp v l]
    rw [W.seamSliding_eq_common_mul_slidingRoot hq0 hq]
    have hpoint : D.s ⟨m - W.ell + (l : Nat), by
        have := W.ell_le
        have := l.isLt
        omega⟩ = W.seamPoints t := by
      unfold seamPoints
      rw [dif_neg ht]
    rw [hpoint]
    unfold seamColumnScale OddSlidingRootBasis.evalMatrix
    simp only [if_neg ht, Matrix.of_apply]
end ColomboGeneralK2.Odd.FanMinorWindow
