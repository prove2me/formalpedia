-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanTN.rightSolidWindow_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:17.73347+00:00
-- url     : https://prove2.me/submissions/a53bbf25-d831-4b3b-8cf4-25fed1c3887c

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Theorems.hex_41.hex_71.Thm_ColomboGeneralK2_Odd_TwoFanTN_rightSolidWindow_cols

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanTN
theorem _root_.solution (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hright : m ≤ colStart)
    (hcol : colStart + k ≤ 2 * m)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol)) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (rightSolidWindow D k rowStart colStart hrow hright hcol).rows
      (rightSolidWindow D k rowStart colStart hrow hright hcol).cols := by
  rw [rightSolidWindow_rows, rightSolidWindow_cols]
  exact hsupp
end ColomboGeneralK2.Odd.TwoFanTN
