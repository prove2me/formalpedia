-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.naturalReindexedY_normalizedYpair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:17.238257+00:00
-- url     : https://prove2.me/submissions/63763ac1-7636-43ae-9cfa-87bb200f9bee

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
import Theorems.hex_3b.hex_2a.Thm_ColomboGeneralK2_VandermondeKernel_pairedColumn_val_eq_abstract
import Theorems.hex_87.hex_63.Thm_ColomboGeneralK2_VandermondeKernel_horizontalBlocks_inl
import Theorems.hex_4b.hex_37.Thm_ColomboGeneralK2_VandermondeKernel_horizontalBlocks_inr
import Theorems.hex_e5.hex_74.Thm_ColomboGeneralK2_VandermondeKernel_naturalColumnEquiv_inl
import Theorems.hex_26.hex_42.Thm_ColomboGeneralK2_VandermondeKernel_naturalColumnEquiv_inr
import Theorems.hex_59.hex_a0.Thm_ColomboGeneralK2_VandermondeKernel_pairWedge_Xpair
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.VandermondeKernel.horizontalBlocks_inl
attribute [local simp] ColomboGeneralK2.VandermondeKernel.horizontalBlocks_inr
attribute [local simp] ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inl
attribute [local simp] ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inr
attribute [local simp] ColomboGeneralK2.VandermondeKernel.pairWedge_Xpair
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat)
    (x : Fin (2 * m) → K) :
    ColomboGeneralK2.naturalReindexedY (normalizedYpair m x) =
      naturalNormalizedKernelMatrix m x := by
  ext row col
  simp only [ColomboGeneralK2.naturalReindexedY,
    ColomboGeneralK2.widePairMatrix, Matrix.submatrix_apply, id_eq,
    Function.comp_apply, normalizedYpair, naturalNormalizedKernelMatrix]
  let p := (ColomboGeneralK2.antiDiagonalPairEquiv (m + 2)).symm
    (ColomboGeneralK2.naturalPowerEquiv m col)
  change normalizedKernelMatrix m x row (pairedColumn m p.1 p.2) =
    normalizedKernelMatrix m x row (naturalColumnEquiv m col)
  congr 1
  apply Fin.ext
  rw [pairedColumn_val_eq_abstract]
  have hp := (ColomboGeneralK2.antiDiagonalPairEquiv (m + 2)).apply_symm_apply
    (ColomboGeneralK2.naturalPowerEquiv m col)
  change ((ColomboGeneralK2.antiDiagonalPairEquiv (m + 2) p :
    Fin (2 * (m + 2))) : Nat) = _
  rw [hp]
  rcases col with (col | col)
  · rfl
  · rfl
end ColomboGeneralK2.VandermondeKernel
