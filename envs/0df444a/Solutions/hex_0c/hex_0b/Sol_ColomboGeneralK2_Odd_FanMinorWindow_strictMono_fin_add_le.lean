-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.strictMono_fin_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:42:10.998104+00:00
-- url     : https://prove2.me/submissions/e096b60c-ef32-4588-aeaa-922f882801de

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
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
theorem _root_.solution {n p : Nat} (f : Fin n → Fin p)
    (hf : StrictMono f) (i : Fin n) (d : Nat) (h : (i : Nat) + d < n) :
    (f i : Nat) + d ≤ (f ⟨(i : Nat) + d, h⟩ : Nat) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hd : (i : Nat) + d < n := by omega
      let j : Fin n := ⟨(i : Nat) + d, hd⟩
      let j' : Fin n := ⟨(i : Nat) + (d + 1), h⟩
      have hjlt : j < j' := by
        change (i : Nat) + d < (i : Nat) + (d + 1)
        omega
      have hstep : (f j : Nat) + 1 ≤ (f j' : Nat) := hf hjlt
      have hrec : (f i : Nat) + d ≤ (f j : Nat) := by
        simpa [j] using ih hd
      calc
        (f i : Nat) + (d + 1) = ((f i : Nat) + d) + 1 := by omega
        _ ≤ (f j : Nat) + 1 := Nat.succ_le_succ hrec
        _ ≤ (f j' : Nat) := hstep
        _ = (f ⟨(i : Nat) + (d + 1), h⟩ : Nat) := by rfl
end ColomboGeneralK2.Odd.FanMinorWindow
