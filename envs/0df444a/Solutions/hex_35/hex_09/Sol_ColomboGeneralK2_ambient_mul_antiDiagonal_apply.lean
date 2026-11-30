-- Prove2me | solution 1 for ColomboGeneralK2.ambient_mul_antiDiagonal_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:24:09.355545+00:00
-- url     : https://prove2.me/submissions/2ce23f69-de7a-4c43-9112-ae32cf097cf2

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (Z : I → Fin (2 * m) → Fin 2 → R) (w : I → R) (U : Finset I)
    (row : Fin (2 * m)) (t : {t // t ∈ U}) (side : Fin 2) :
    (ambientPairMatrix Z U * antiDiagonalBlockMatrix w U) row (t, side) =
      ∑ b : Fin 2, Z t.1 row b * skewPairBlock (w t.1) b side := by
  rw [Matrix.mul_apply]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ b : Fin 2,
        ambientPairMatrix Z U row (t, b) *
          antiDiagonalBlockMatrix w U (t, b) (t, side) := by
      apply Fintype.sum_eq_single t
      intro u hut
      simp [antiDiagonalBlockMatrix, hut]
    _ = _ := by simp [ambientPairMatrix, antiDiagonalBlockMatrix]
end ColomboGeneralK2
