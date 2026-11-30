-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.bl_fanMinor_eq_zero_of_rho_eq_upper_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:01.296483+00:00
-- url     : https://prove2.me/submissions/1fcce8c4-3631-4716-9683-591339ac71c6

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Theorems.hex_4e.hex_77.Thm_ColomboGeneralK2_Odd_FanMinorWindow_bl_fanMinor_eq_zero_of_rho_eq_upper_b_eq_one
import Theorems.hex_b6.hex_62.Thm_ColomboGeneralK2_Odd_FanMinorWindow_bl_fanMinor_eq_zero_of_rho_eq_upper


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution
    (W : FanMinorWindow D) (hell : 0 < W.ell) (hb : 0 < W.b)
    (hrho : W.rho = W.upper hell) : (W.bl hb).fanMinor = 0 := by
  by_cases hb2 : 1 < W.b
  · exact W.bl_fanMinor_eq_zero_of_rho_eq_upper hell hb2 hrho
  · apply W.bl_fanMinor_eq_zero_of_rho_eq_upper_b_eq_one hell hb
      (by omega) hrho
end ColomboGeneralK2.Odd.FanMinorWindow
