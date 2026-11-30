-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:41:51.146529+00:00
-- url     : https://prove2.me/submissions/fee11054-c2a1-40ab-809d-34ff4778e35b

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanData
theorem _root_.solution (q : Fin (2 * m)) :
    D.openKnot (D.mergeOpenIndex q) = D.z q := by
  unfold openKnot mergeOpenIndex
  have hm := D.hm
  have hq := q.isLt
  dsimp only
  split_ifs with hA hZ
  · omega
  · congr 1
    apply Fin.ext
    simp
  · omega
end ColomboGeneralK2.Odd.TwoFanData
