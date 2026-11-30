-- Prove2me | solution 1 for ColomboGeneralK2.Odd.columnGap_plucker_step_of_superdiag_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:11.594162+00:00
-- url     : https://prove2.me/submissions/32eec9fd-e87a-49e5-89b0-8d6594b7d970

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_41.hex_3a.Thm_ColomboGeneralK2_Odd_columnGap_plucker_step
import Theorems.hex_24.hex_79.Thm_ColomboGeneralK2_Odd_bigPJ_gap_diagonalSupported
import Theorems.hex_47.hex_0a.Thm_ColomboGeneralK2_Odd_common_gap_diagonalSupported
import Theorems.hex_fb.hex_6b.Thm_ColomboGeneralK2_Odd_smallJOne_gap_diagonalSupported
import Theorems.hex_9a.hex_c0.Thm_ColomboGeneralK2_Odd_smallJLast_gap_diagonalSupported
import Theorems.hex_e6.hex_d9.Thm_ColomboGeneralK2_Odd_den_gap_diagonalSupported

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hsuper : ∀ t : Fin (n + 1),
      0 < A (rows t.castSucc) (cols t.succ))
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat))
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols)
    (hSame : ∀ (subCols : Fin (n + 2) ↪o Fin c),
      embeddingDispersion subCols < embeddingDispersion cols →
      DiagonalSupported S rows subCols →
        0 < matrixMinor A rows subCols) :
    0 < matrixMinor A rows cols := by
  apply columnGap_plucker_step S rows cols i hgap
  · exact common_gap_diagonalSupported S rows cols hsupp i hgap
  · exact den_gap_diagonalSupported S rows cols hsupp hsuper i hgap
  · exact smallJOne_gap_diagonalSupported S rows cols hsupp i hgap
  · exact bigPJ_gap_diagonalSupported S rows cols hsupp hsuper i hgap
  · exact smallJLast_gap_diagonalSupported S rows cols hsuper i hgap
  · exact hLower
  · exact hSame
end ColomboGeneralK2.Odd
