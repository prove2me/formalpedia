-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_pos_one_of_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:25.813053+00:00
-- url     : https://prove2.me/submissions/e991d1ca-8969-4153-8c8f-423afb19ba7c

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_52.hex_b2.Thm_ColomboGeneralK2_Odd_DiagonalSupported_entry_pos


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin 1 ↪o Fin r) (cols : Fin 1 ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols) :
    0 < matrixMinor A rows cols := by
  rw [matrixMinor_one]
  exact hsupp.entry_pos 0
end ColomboGeneralK2.Odd
