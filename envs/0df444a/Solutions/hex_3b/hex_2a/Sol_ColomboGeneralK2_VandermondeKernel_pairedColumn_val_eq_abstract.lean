-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.pairedColumn_val_eq_abstract
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:58.85722+00:00
-- url     : https://prove2.me/submissions/e3513a3f-532b-4830-8a9f-2cc956a5bc70

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
import Theorems.hex_87.hex_63.Thm_ColomboGeneralK2_VandermondeKernel_horizontalBlocks_inl
import Theorems.hex_4b.hex_37.Thm_ColomboGeneralK2_VandermondeKernel_horizontalBlocks_inr
import Theorems.hex_e5.hex_74.Thm_ColomboGeneralK2_VandermondeKernel_naturalColumnEquiv_inl
import Theorems.hex_26.hex_42.Thm_ColomboGeneralK2_VandermondeKernel_naturalColumnEquiv_inr
import Theorems.hex_59.hex_a0.Thm_ColomboGeneralK2_VandermondeKernel_pairWedge_Xpair
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_a4.hex_1c.Thm_ColomboGeneralK2_antiDiagonalPairEquiv_left_value
import Theorems.hex_76.hex_07.Thm_ColomboGeneralK2_antiDiagonalPairEquiv_right_value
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
theorem _root_.solution (m : Nat) (t : Fin (m + 2))
    (side : Fin 2) :
    (pairedColumn m t side : Nat) =
      (ColomboGeneralK2.antiDiagonalPairEquiv (m + 2) (t, side) : Nat) := by
  fin_cases side
  · change (pairedColumn m t 0 : Nat) =
      (ColomboGeneralK2.antiDiagonalPairEquiv (m + 2) (t, 0) : Nat)
    simpa [pairedColumn] using
      (ColomboGeneralK2.antiDiagonalPairEquiv_left_value t).symm
  · change (pairedColumn m t 1 : Nat) =
      (ColomboGeneralK2.antiDiagonalPairEquiv (m + 2) (t, 1) : Nat)
    rw [ColomboGeneralK2.antiDiagonalPairEquiv_right_value]
    simp only [pairedColumn_one]
    omega
end ColomboGeneralK2.VandermondeKernel
