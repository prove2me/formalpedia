-- Prove2me | solution 2 for ColomboGeneralK2.Odd.FanMinorWindow.fanCols_left_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:56.783686+00:00
-- url     : https://prove2.me/submissions/c6caceb9-31d5-4769-8e0c-412959abce7e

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
theorem _root_.solution (W : FanMinorWindow D) (t : Fin W.ell) :
    ((W.fanCols (Fin.castAdd W.b t) : Fin (2 * m)) : Nat) =
      m - W.ell + (t : Nat) := by
  change (fanColValue W (Fin.castAdd W.b t) : Nat) = _
  simp [fanColValue]
end ColomboGeneralK2.Odd.FanMinorWindow
