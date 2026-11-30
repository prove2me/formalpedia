-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairDet_owner_laplace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:27.402274+00:00
-- url     : https://prove2.me/submissions/3f3d9de9-39f2-43af-a477-90e8defa587b

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_68.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_left_mate
import Theorems.hex_8a.hex_73.Thm_ColomboGeneralK2_pairColumnEquiv_right_mate
import Theorems.hex_53.hex_7a.Thm_P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_left__80dc69f61e05
import Theorems.hex_21.hex_44.Thm_P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_right__1ce2ae24d4fb
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) :
    selectedPairDet Z pairs =
      ∑ h : Fin (n + 1), ∑ k : Fin (2 * n + 1),
        (-1 : R) ^ (k : Nat) * pairWedge Z (pairs.get h) 0 (Fin.succ k) *
          selectedPairDet (eraseFirstPartnerRows Z k) (erasePairVector pairs h) := by
  rw [selectedPairDet, Matrix.det_succ_row_zero]
  let f : Fin (2 * (n + 1)) → R := fun j ↦
    (-1 : R) ^ (j : Nat) * selectedPairMatrix Z pairs 0 j *
      ((selectedPairMatrix Z pairs).submatrix Fin.succ j.succAbove).det
  change (∑ j : Fin (2 * (n + 1)), f j) = _
  rw [← (pairColumnEquiv (n + 1)).sum_comp f]
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro h
  rw [Fin.sum_univ_two]
  dsimp [f]
  rw [Matrix.det_succ_column _ (reducedPairCol h),
    Matrix.det_succ_column _ (reducedPairCol h)]
  simp only [Matrix.submatrix_apply]
  simp_rw [pairColumnEquiv_left_mate, pairColumnEquiv_right_mate]
  simp only [selectedPairMatrix, Equiv.symm_apply_apply]
  simp_rw [selectedPairMatrix_owner_cofactor_left',
    selectedPairMatrix_owner_cofactor_right']
  simp only [selectedPairDet]
  simp only [reducedPairCol]
  simp only [pow_add, pow_mul, neg_sq, one_pow, mul_one]
  simp only [pairWedge]
  have hsign0 : (-1 : R) ^ ((pairColumnEquiv (n + 1)) (h, 0) : Nat) = 1 := by
    simp [pairColumnEquiv, pow_mul]
  have hsign1 : (-1 : R) ^ ((pairColumnEquiv (n + 1)) (h, 1) : Nat) = -1 := by
    simp [pairColumnEquiv, pow_mul, pow_add]
  rw [hsign0, hsign1]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring
end ColomboGeneralK2
