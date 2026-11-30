-- Prove2me | solution 1 for ColomboGeneralK2.completionMatrix_submatrix_shuffle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:26:13.844233+00:00
-- url     : https://prove2.me/submissions/cde4a673-22df-4320-9f6a-3ae2130989be

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution
    {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix κ ι R) (e : Equiv.Perm (ι ⊕ κ)) :
    (completionMatrix C e).submatrix id e =
      Matrix.fromBlocks
        ((normalizedTop C).submatrix id (e ∘ Sum.inl))
        ((normalizedTop C).submatrix id (e ∘ Sum.inr)) 0 1 := by
  ext (i | j) (a | b) <;>
    simp [completionMatrix, complementSelector, Matrix.fromBlocks,
      Matrix.one_apply, Function.comp_def]
end ColomboGeneralK2
