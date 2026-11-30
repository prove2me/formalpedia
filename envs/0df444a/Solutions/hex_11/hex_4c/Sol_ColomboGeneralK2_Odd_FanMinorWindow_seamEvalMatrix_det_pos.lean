-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamEvalMatrix_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:30.366234+00:00
-- url     : https://prove2.me/submissions/738bc63a-35ab-46c0-b11b-34d81daf4e9d

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_5a.hex_49.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamPoints_strictMono
import Theorems.hex_f5.hex_76.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamA_lt_seamB
import Theorems.hex_72.hex_8d.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_evalMatrix_pos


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
    0 < (OddSlidingRootBasis.evalMatrix W.q W.seamA W.seamB W.seamPoints).det := by
  exact OddSlidingRootBasis.det_evalMatrix_pos W.q W.seamA W.seamB W.seamPoints
    (W.seamA_lt_seamB hq) (W.seamPoints_strictMono hell hb hq hsupp)
end ColomboGeneralK2.Odd.FanMinorWindow
