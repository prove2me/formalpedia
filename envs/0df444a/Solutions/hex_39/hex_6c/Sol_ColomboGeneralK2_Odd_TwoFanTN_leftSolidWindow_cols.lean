-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanTN.leftSolidWindow_cols
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:54:19.122789+00:00
-- url     : https://prove2.me/submissions/1a76aaf6-3ed3-408c-863d-a13216f0a9be

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanTN
theorem _root_.solution (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart + k ≤ m)
    (hcol : colStart + k ≤ 2 * m) :
    (leftSolidWindow D k rowStart colStart hrow hleft).cols =
      intervalOrderEmb colStart hcol := by
  ext t
  change colStart + (t : Nat) = colStart + (t : Nat)
  rfl
end ColomboGeneralK2.Odd.TwoFanTN
