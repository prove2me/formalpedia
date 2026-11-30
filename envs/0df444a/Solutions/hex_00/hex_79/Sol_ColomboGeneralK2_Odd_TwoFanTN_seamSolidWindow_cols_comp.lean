-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_cols_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:54:26.405371+00:00
-- url     : https://prove2.me/submissions/b5d872f1-15b6-413b-b6fb-92bed3fcd85a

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
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m) :
    (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).fanCols =
      (seamSolidOrderIso D k rowStart colStart hrow hleft hcross hcol).toOrderEmbedding.comp
        (intervalOrderEmb colStart hcol) := by
  let W := seamSolidWindow D k rowStart colStart hrow hleft hcross hcol
  let e := seamSolidOrderIso D k rowStart colStart hrow hleft hcross hcol
  -- The two pieces have respectively the ambient values below and above `m`.
  ext t
  have he : (e t : Nat) = (t : Nat) := by
    change ((Fin.castOrderIso
      (seamSolidWindow_q D k rowStart colStart hrow hleft hcross hcol)) t : Nat) =
        (t : Nat)
    rw [Fin.castOrderIso_apply]
    exact Fin.val_cast _ _
  change (W.fanColValue t : Nat) = colStart + (e t : Nat)
  unfold FanMinorWindow.fanColValue
  by_cases ht : (t : Nat) < W.ell
  · rw [dif_pos ht]
    change m - (m - colStart) + (t : Nat) = colStart + (e t : Nat)
    have ht' : (t : Nat) < m - colStart := ht
    omega
  · rw [dif_neg ht]
    change m + 0 + ((t : Nat) - (m - colStart)) = colStart + (e t : Nat)
    have ht' : ¬ (t : Nat) < m - colStart := ht
    have htq := t.isLt
    omega
end ColomboGeneralK2.Odd.TwoFanTN
