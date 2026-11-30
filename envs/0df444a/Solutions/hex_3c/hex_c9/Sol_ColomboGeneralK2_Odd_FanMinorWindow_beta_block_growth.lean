-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.beta_block_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:38.814137+00:00
-- url     : https://prove2.me/submissions/158ca960-2012-44c4-8758-582316f8a9d4

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) (hb : 0 < W.b)
    (t : Fin W.b) :
    (D.beta ⟨W.c + (t : Nat), by
      have := W.cb_le
      have := t.isLt
      omega⟩ : Nat) + (W.b - 1 - (t : Nat)) ≤
      (D.beta ⟨W.c + W.b - 1, by
        have := W.cb_le
        omega⟩ : Nat) := by
  have htarget : W.c + (t : Nat) + (W.b - 1 - (t : Nat)) =
      W.c + W.b - 1 := by
    have := t.isLt
    omega
  have hlt : W.c + (t : Nat) + (W.b - 1 - (t : Nat)) < m := by
    rw [htarget]
    have := W.cb_le
    omega
  have h := strictMono_fin_add_le D.beta D.beta_strictMono
    ⟨W.c + (t : Nat), by
      have := W.cb_le
      have := t.isLt
      omega⟩
    (W.b - 1 - (t : Nat)) hlt
  simpa [htarget] using h
end ColomboGeneralK2.Odd.FanMinorWindow
