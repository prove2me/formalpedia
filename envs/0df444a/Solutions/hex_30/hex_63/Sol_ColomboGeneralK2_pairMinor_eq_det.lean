-- Prove2me | solution 1 for ColomboGeneralK2.pairMinor_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:19:52.402182+00:00
-- url     : https://prove2.me/submissions/8f46fe1b-236d-4024-881a-3aac2b7f72b0

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution (Z : I → Fin 4 → Fin 2 → R) (t u : I) :
    pairMinor Z t u = (pairMatrix Z t u).det := by
  have hval2 : ((2 : Fin 4) : Nat) = 2 := rfl
  have hval3 : ((3 : Fin 4) : Nat) = 3 := rfl
  have hs0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have hs1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have ha00 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := by decide
  have ha01 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := by decide
  have ha02 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := by decide
  have ha10 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := by decide
  have ha11 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := by decide
  have ha12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have ha20 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := by decide
  have ha21 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := by decide
  have ha22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have ha30 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := by decide
  have ha31 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := by decide
  have ha32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  have hm00 : pairMatrix Z t u 0 0 = Z t 0 0 := rfl
  have hm01 : pairMatrix Z t u 0 1 = Z t 0 1 := rfl
  have hm02 : pairMatrix Z t u 0 2 = Z u 0 0 := rfl
  have hm03 : pairMatrix Z t u 0 3 = Z u 0 1 := rfl
  have hm10 : pairMatrix Z t u 1 0 = Z t 1 0 := rfl
  have hm11 : pairMatrix Z t u 1 1 = Z t 1 1 := rfl
  have hm12 : pairMatrix Z t u 1 2 = Z u 1 0 := rfl
  have hm13 : pairMatrix Z t u 1 3 = Z u 1 1 := rfl
  have hm20 : pairMatrix Z t u 2 0 = Z t 2 0 := rfl
  have hm21 : pairMatrix Z t u 2 1 = Z t 2 1 := rfl
  have hm22 : pairMatrix Z t u 2 2 = Z u 2 0 := rfl
  have hm23 : pairMatrix Z t u 2 3 = Z u 2 1 := rfl
  have hm30 : pairMatrix Z t u 3 0 = Z t 3 0 := rfl
  have hm31 : pairMatrix Z t u 3 1 = Z t 3 1 := rfl
  have hm32 : pairMatrix Z t u 3 2 = Z u 3 0 := rfl
  have hm33 : pairMatrix Z t u 3 3 = Z u 3 1 := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_one, hval2, hval3,
    hs0, hs1, hs2, ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22, ha30, ha31, ha32,
    hm00, hm01, hm02, hm03, hm10, hm11, hm12, hm13, hm20, hm21, hm22, hm23,
    hm30, hm31, hm32, hm33, pairMinor, wedgeEntry]
  ring
end ColomboGeneralK2
