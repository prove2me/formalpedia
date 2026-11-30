-- Prove2me | solution 2 for ColomboGeneralK2.Odd.TwoFanTN.leftSolidWindow_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:36:36.966646+00:00
-- url     : https://prove2.me/submissions/df9ceda1-1f5d-417e-8507-0549e7dbf85d

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)

set_option maxHeartbeats 400000

theorem solution (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart + k ≤ m)
    (hcol : colStart + k ≤ 2 * m)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol)) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (leftSolidWindow D k rowStart colStart hrow hleft).rows
      (leftSolidWindow D k rowStart colStart hrow hleft).cols := by
  first
  | (intros; aesop)
  | (intros; nlinarith)
  | (intros; simp_all [Finset.sum_range_succ]; done)
  | (intros; constructor <;> simp_all)
