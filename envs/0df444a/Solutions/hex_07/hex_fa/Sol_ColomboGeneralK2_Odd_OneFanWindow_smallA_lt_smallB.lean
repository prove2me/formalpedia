-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.smallA_lt_smallB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:53:24.499139+00:00
-- url     : https://prove2.me/submissions/fa2a0676-708a-4723-8a48-af40432f4693

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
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
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rootAt_eq_openKnot

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D) (hq : W.q ≤ m - 1)
    (i j : Nat) (hij : i < j) (hj : j < W.q) :
    W.smallA j < W.smallB i := by
  have hm := D.hm
  have hrows := W.rows_le
  have hjm : j < m - 1 := lt_of_lt_of_le hj hq
  have hiq : i < W.q := lt_trans hij hj
  have hx : W.rho + j < 4 * m - 2 := by omega
  have hy : W.rho + (m - 1 + i) < 4 * m - 2 := by omega
  rw [smallA, smallB, W.rootAt_eq_openKnot _ hx,
    W.rootAt_eq_openKnot _ hy]
  unfold TwoFanData.openKnot
  by_cases hxA : W.rho + j < m - 1
  · simp only [dif_pos hxA]
    have hyA : ¬ W.rho + (m - 1 + i) < m - 1 := by omega
    simp only [dif_neg hyA]
    by_cases hyZ : W.rho + (m - 1 + i) < 3 * m - 1
    · simp only [dif_pos hyZ]
      exact D.leftAnchor_lt _
    · simp only [dif_neg hyZ]
      exact lt_trans (D.leftAnchor_lt ⟨0, by omega⟩)
        (D.lt_rightAnchor ⟨0, by omega⟩)
  · simp only [dif_neg hxA]
    have hxZ : W.rho + j < 3 * m - 1 := by omega
    simp only [dif_pos hxZ]
    have hyA : ¬ W.rho + (m - 1 + i) < m - 1 := by omega
    simp only [dif_neg hyA]
    by_cases hyZ : W.rho + (m - 1 + i) < 3 * m - 1
    · simp only [dif_pos hyZ]
      apply D.z_strict
      change (W.rho + j) - (m - 1) <
        (W.rho + (m - 1 + i)) - (m - 1)
      omega
    · simp only [dif_neg hyZ]
      exact D.lt_rightAnchor _
end ColomboGeneralK2.Odd.OneFanWindow
