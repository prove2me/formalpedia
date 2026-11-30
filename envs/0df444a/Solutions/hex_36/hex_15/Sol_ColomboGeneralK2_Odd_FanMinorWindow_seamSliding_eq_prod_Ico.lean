-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamSliding_eq_prod_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:35.563519+00:00
-- url     : https://prove2.me/submissions/4c2de060-a497-4066-a06f-b4421f1bdbe2

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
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
section
open scoped BigOperators
open Finset Matrix Polynomial
namespace ColomboGeneralK2.Odd
noncomputable section
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
private theorem prod_fin_shift_eq_prod_Ico (d a : Nat) (f : Nat → ℝ) :
    (∏ h : Fin d, f (a + (h : Nat))) = ∏ k ∈ Ico a (a + d), f k := by
  rw [Finset.prod_fin_eq_prod_range]
  calc
    (∏ x ∈ range d, if h : x < d then f (a + x) else 1) =
        ∏ x ∈ range d, f (a + x) := by
      apply Finset.prod_congr rfl
      intro x hx
      simp [Finset.mem_range.mp hx]
    _ = _ := by
      rw [Finset.prod_Ico_eq_prod_range]
      simp
end FanMinorWindow
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) (v : Fin W.q) (y : ℝ) :
    W.seamSliding v y =
      ∏ k ∈ Ico ((v : Nat) + 1) ((v : Nat) + 1 + (m - 2)),
        (y - W.seamKnot k) := by
  unfold seamSliding
  simp_rw [← W.seamKnot_slide v]
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    (prod_fin_shift_eq_prod_Ico (m - 2) ((v : Nat) + 1)
      (fun k ↦ y - W.seamKnot k))
end ColomboGeneralK2.Odd.FanMinorWindow
