-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.fullSlidingAt_eq_smallCommon_mul_evalMatrix_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:52.838314+00:00
-- url     : https://prove2.me/submissions/f9cce848-840c-4a09-b12e-3129397e95bb

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
import Theorems.hex_39.hex_e0.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingAt_eq_prod_Ico_roots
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
theorem _root_.solution
    (W : OneFanWindow D) (hq : W.q ≤ m - 1)
    (v : Fin W.q) (y : ℝ) :
    fullSlidingAt D (W.rows v) y = W.smallCommon y *
      OddSlidingRootBasis.evalMatrix W.q W.smallA W.smallB (fun _ ↦ y) v
        ⟨0, Nat.zero_lt_of_lt v.isLt⟩ := by
  classical
  let f : Nat → ℝ := fun n ↦ y - W.rootAt n
  have hvq : (v : Nat) + 1 ≤ W.q := by omega
  have hvm : (v : Nat) + 1 ≤ m - 1 := le_trans hvq hq
  have hlate :
      (Finset.range (v : Nat)).prod (fun h ↦ y - W.smallB h) =
        (Ico (m - 1) (m - 1 + (v : Nat))).prod f := by
    rw [Finset.prod_Ico_eq_prod_range]
    simp only [Nat.add_sub_cancel_left]
    apply Finset.prod_congr rfl
    intro h hh
    simp [smallB]
  have hearly :
      (Ico ((v : Nat) + 1) W.q).prod (fun h ↦ y - W.smallA h) =
        (Ico ((v : Nat) + 1) W.q).prod f := by
    apply Finset.prod_congr rfl
    intro h hh
    simp [f, smallA]
  rw [fullSlidingAt_eq_prod_Ico_roots]
  change (Ico ((v : Nat) + 1) ((v : Nat) + m - 1)).prod f = _
  rw [← Finset.prod_Ico_consecutive f hvm (by omega)]
  rw [← Finset.prod_Ico_consecutive f hvq hq]
  rw [smallCommon]
  change (_ * _) * _ = _ *
    (OddSlidingRootBasis.slidingRoot W.q W.smallA W.smallB v).eval y
  rw [OddSlidingRootBasis.slidingRoot, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_prod]
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hlate, hearly]
  simp only [f]
  have hupper : (v : Nat) + m - 1 = (v : Nat) + (m - 1) := by omega
  rw [hupper]
  ring_nf
end ColomboGeneralK2.Odd.OneFanWindow
