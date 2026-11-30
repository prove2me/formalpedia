-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairMatrix_det_ofFn_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:44.111813+00:00
-- url     : https://prove2.me/submissions/fcb1267a-7267-4b9e-b69f-27a9da9cf23e

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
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
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (x : Fin m → Fin s)
    (σ : Equiv.Perm (Fin m)) :
    (selectedPairMatrix Z (List.Vector.ofFn (x ∘ σ))).det =
      (selectedPairMatrix Z (List.Vector.ofFn x)).det := by
  classical
  let τ : Equiv.Perm (Fin (2 * m)) :=
    (pairColumnEquiv m).permCongr (pairBlockPerm σ)
  have hmatrix : selectedPairMatrix Z (List.Vector.ofFn (x ∘ σ)) =
      (selectedPairMatrix Z (List.Vector.ofFn x)).submatrix id τ := by
    ext row col
    let qside := (pairColumnEquiv m).symm col
    have hcol : col = pairColumnEquiv m qside :=
      (pairColumnEquiv m).apply_symm_apply col |>.symm
    rw [hcol]
    simp [selectedPairMatrix, Matrix.submatrix_apply, List.Vector.get_ofFn,
      Function.comp_apply, τ, qside, Equiv.permCongr_apply, pairBlockPerm]
  rw [hmatrix, Matrix.det_permute', Equiv.Perm.sign_permCongr,
    pairBlockPerm_sign]
  simp
end ColomboGeneralK2
