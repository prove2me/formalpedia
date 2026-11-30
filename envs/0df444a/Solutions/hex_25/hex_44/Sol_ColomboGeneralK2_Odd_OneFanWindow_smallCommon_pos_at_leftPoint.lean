-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.smallCommon_pos_at_leftPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:26.227137+00:00
-- url     : https://prove2.me/submissions/e6f02b02-7dd7-424f-9ac0-b09eae181a50

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_55.hex_65.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_diagonalSupported_iff
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_da.hex_98.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_lt_z_of_lt_mergeOpenIndex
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


attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rootAt_eq_openKnot

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D)
    (hside : W.side = .left) (_hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) (p : Fin W.q) : 0 < W.smallCommon (W.leftPoints p) := by
  have hm := D.hm
  have hqpos : 0 < W.q := Nat.zero_lt_of_lt p.isLt
  have hfirst := (W.left_diagonalSupported_iff hside hqpos).mp hsupp
  rw [smallCommon]
  apply Finset.prod_pos
  intro n hn
  have hn' := Finset.mem_Ico.mp hn
  let j : Fin m := ⟨W.c + (p : Nat), by
    have := W.cq_le
    have := p.isLt
    omega⟩
  have hroot : W.rho + n < 4 * m - 2 := by
    have hrows := W.rows_le
    omega
  rw [W.rootAt_eq_openKnot n hroot]
  change 0 < D.s j - D.openKnot ⟨W.rho + n, hroot⟩
  apply sub_pos.mpr
  change D.openKnot ⟨W.rho + n, hroot⟩ < D.z (D.alpha j)
  apply D.openKnot_lt_z_of_lt_mergeOpenIndex
  have hfirstGrow : (D.alpha (W.firstLabel hqpos) : Nat) ≤
      (D.alpha j : Nat) := by
    apply D.alpha_strictMono.monotone
    change W.c ≤ W.c + (p : Nat)
    omega
  change W.rho + n < m - 1 + (D.alpha j : Nat)
  omega
end ColomboGeneralK2.Odd.OneFanWindow
