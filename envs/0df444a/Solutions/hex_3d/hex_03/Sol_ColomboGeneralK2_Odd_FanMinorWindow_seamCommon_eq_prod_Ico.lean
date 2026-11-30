-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_eq_prod_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:45:05.125926+00:00
-- url     : https://prove2.me/submissions/02517050-2b42-47b4-8e75-13396ca9bfcb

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
private theorem prod_fin_if_ge_eq_prod_Ico (d q : Nat) (f : Nat → ℝ) :
    (∏ h : Fin d, if q ≤ (h : Nat) then f h else 1) =
      ∏ h ∈ Ico q d, f h := by
  rw [Finset.prod_fin_eq_prod_range]
  calc
    (∏ x ∈ range d,
        if hx : x < d then (if q ≤ x then f x else 1) else 1) =
        ∏ x ∈ range d, if q ≤ x then f x else 1 := by
      apply Finset.prod_congr rfl
      intro x hx
      simp [Finset.mem_range.mp hx]
    _ = ∏ x ∈ (range d).filter (q ≤ ·), f x := by
      rw [Finset.prod_filter]
    _ = ∏ h ∈ Ico q d, f h := by
      apply Finset.prod_congr
      · ext x
        simp only [mem_filter, mem_range, mem_Ico]
        constructor <;> omega
      · intro x hx
        rfl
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
theorem _root_.solution (W : FanMinorWindow D) (hq : 0 < W.q) (y : ℝ) :
    W.seamCommon hq y =
      ∏ h ∈ Ico (W.q - 1) (m - 2), (y - W.seamKnot (h + 1)) := by
  calc
    W.seamCommon hq y =
        ∏ h : Fin (m - 2),
          if W.q - 1 ≤ (h : Nat) then y - W.seamKnot ((h : Nat) + 1) else 1 := by
      unfold seamCommon
      apply Finset.prod_congr rfl
      intro h hh
      have heq : (W.q - 1 ≤ (h : Nat)) ↔ W.q ≤ (h : Nat) + 1 := by omega
      by_cases hge : W.q ≤ (h : Nat) + 1
      · rw [if_pos (heq.mpr hge), if_pos (heq.mpr hge)]
        congr 2
        have hrow : (⟨W.rho, by
            have hrows := W.rows_le
            have hm := D.hm
            change W.rho + (W.ell + W.b) ≤ 3 * m - 1 at hrows
            change 0 < W.ell + W.b at hq
            omega⟩ : Fin (3 * m - 1)) = W.fanRows ⟨0, hq⟩ := by
          apply Fin.ext
          rfl
        rw [hrow]
        simpa using (W.seamKnot_slide ⟨0, hq⟩ h).symm
      · have hn : ¬ W.q - 1 ≤ (h : Nat) := by omega
        rw [if_neg hn, if_neg hn]
    _ = _ := prod_fin_if_ge_eq_prod_Ico (m - 2) (W.q - 1)
      (fun h ↦ y - W.seamKnot (h + 1))
end ColomboGeneralK2.Odd.FanMinorWindow
