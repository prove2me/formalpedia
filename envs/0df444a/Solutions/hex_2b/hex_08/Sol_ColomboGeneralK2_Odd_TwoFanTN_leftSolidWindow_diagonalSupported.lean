-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanTN.leftSolidWindow_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:02.165412+00:00
-- url     : https://prove2.me/submissions/090fb584-b846-461d-bec2-b1cc44a078c8

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Theorems.hex_39.hex_6c.Thm_ColomboGeneralK2_Odd_TwoFanTN_leftSolidWindow_cols

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanTN
theorem _root_.solution (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart + k ≤ m)
    (hcol : colStart + k ≤ 2 * m)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol)) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (leftSolidWindow D k rowStart colStart hrow hleft).rows
      (leftSolidWindow D k rowStart colStart hrow hleft).cols := by
  rw [leftSolidWindow_rows, leftSolidWindow_cols]
  exact hsupp
end ColomboGeneralK2.Odd.TwoFanTN
