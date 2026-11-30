-- Prove2me | solution 1 for ColomboGeneralK2.Odd.criticalSplit_determinant_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:34.552717+00:00
-- url     : https://prove2.me/submissions/391c5a64-59f1-40b5-95df-c29158a3ba2a

import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Theorems.hex_a9.hex_18.Thm_ColomboGeneralK2_Odd_criticalSplit_isTotallyNonnegative_rectangular
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat}
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (B : Matrix (Fin (2 * m)) (Fin (3 * m - 1)) ℝ)
    (C : Matrix (Fin (3 * m - 1)) (Fin (2 * m)) ℝ)
    (hfactor : H = B * C)
    (hB : IsTotallyNonnegative B) (hC : IsTotallyNonnegative C) :
    0 ≤ H.det := by
  have hH := criticalSplit_isTotallyNonnegative_rectangular H B C hfactor hB hC
  have hfull := hH (2 * m) (OrderEmbedding.id _) (OrderEmbedding.id _)
  simpa [matrixMinor] using hfull
end ColomboGeneralK2.Odd
