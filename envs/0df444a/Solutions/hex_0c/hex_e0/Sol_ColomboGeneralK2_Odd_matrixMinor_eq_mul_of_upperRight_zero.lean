-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_upperRight_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:48:25.241237+00:00
-- url     : https://prove2.me/submissions/2853f322-1137-4d62-8252-6196ebdb8fab

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c a b : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin (a + b) ↪o Fin r) (cols : Fin (a + b) ↪o Fin c)
    (hzero : ∀ i : Fin a, ∀ j : Fin b,
      A (rows (Fin.castAdd b i)) (cols (Fin.natAdd a j)) = 0) :
    matrixMinor A rows cols =
      matrixMinor A (prefixOrderEmb rows) (prefixOrderEmb cols) *
      matrixMinor A (suffixOrderEmb rows) (suffixOrderEmb cols) := by
  let X : Matrix (Fin (a + b)) (Fin (a + b)) ℝ := A.submatrix rows cols
  let P : Matrix (Fin a) (Fin a) ℝ :=
    A.submatrix (prefixOrderEmb rows) (prefixOrderEmb cols)
  let Q : Matrix (Fin b) (Fin b) ℝ :=
    A.submatrix (suffixOrderEmb rows) (suffixOrderEmb cols)
  let L : Matrix (Fin b) (Fin a) ℝ :=
    A.submatrix (suffixOrderEmb rows) (prefixOrderEmb cols)
  have hblocks :
      X.submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks P (0 : Matrix (Fin a) (Fin b) ℝ) L Q := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simpa [X] using hzero i j
    · rfl
    · rfl
  rw [matrixMinor, matrixMinor, matrixMinor]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv X]
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂]
end ColomboGeneralK2.Odd
