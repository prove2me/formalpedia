-- Prove2me | solution 1 for RleRelaxationV3.simplex_weighted_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:01:34.062843+00:00
-- url     : https://prove2.me/submissions/9a1e51bd-ccba-45f8-8306-ad753f61cfa6

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_c7.hex_65.Thm_RleRelaxationV3_int_mul_nn
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos
import Theorems.hex_28.hex_07.Thm_RleRelaxationV3_qLe_max_left
import Theorems.hex_2d.hex_7d.Thm_RleRelaxationV3_qLe_max_right
import Theorems.hex_a1.hex_ea.Thm_RleRelaxationV3_qLe_trans

open RleRelaxationV3

theorem solution (p0 Lam : Q)
    (hp0 : qLe qZero p0) (hp1 : qLe p0 qOne) (hLam : qLe ⟨27, 25, by decide⟩ Lam)
    (heq : qEq ⟨9, 34, by decide⟩ (qMax p0 (qMul (qMul ⟨1, 3, by decide⟩ (qSub qOne p0)) Lam))) :
    qEq p0 ⟨9, 34, by decide⟩ ∧ qEq Lam ⟨27, 25, by decide⟩ := by
  have _ := hp0
  have hmax_le : qLe (qMax p0 (qMul (qMul ⟨1, 3, by decide⟩ (qSub qOne p0)) Lam)) ⟨9, 34, by decide⟩ := by
    dsimp only [qEq, qLe] at heq ⊢; omega
  have hp_le : qLe p0 ⟨9, 34, by decide⟩ := qLe_trans (qLe_max_left _ _) hmax_le
  have h2_le : qLe (qMul (qMul ⟨1, 3, by decide⟩ (qSub qOne p0)) Lam) ⟨9, 34, by decide⟩ :=
    qLe_trans (qLe_max_right _ _) hmax_le
  have h1mp : 0 ≤ (p0.den : Int) - p0.num := by dsimp only [qLe, qOne] at hp1; omega
  have hdp := qDen_pos p0; have hdL := qDen_pos Lam
  have hp_le' : 34 * p0.num ≤ 9 * (p0.den : Int) := by dsimp only [qLe] at hp_le; omega
  have hL : 27 * (Lam.den : Int) ≤ 25 * Lam.num := by dsimp only [qLe] at hLam; omega
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  dsimp only [qLe, qMul, qSub, qAdd, qNeg, qOne] at h2_le
  simp only [Int.natCast_mul, h1c, h3c] at h2_le
  have hterm1 : 0 ≤ (25 * Lam.num - 27 * (Lam.den : Int)) * (34 * ((p0.den : Int) - p0.num)) :=
    int_mul_nn (by omega) (by omega)
  have hterm2 : 0 ≤ 27 * (9 * (p0.den : Int) - 34 * p0.num) * (Lam.den : Int) :=
    int_mul_nn (by omega) (Int.le_of_lt hdL)
  have hid :
      25 * (1 * (1 * (p0.den : Int) + -p0.num * 1) * Lam.num * 34 - 9 * (3 * (1 * (p0.den : Int)) * (Lam.den : Int))) =
      (25 * Lam.num - 27 * (Lam.den : Int)) * (34 * ((p0.den : Int) - p0.num)) +
      27 * (9 * (p0.den : Int) - 34 * p0.num) * (Lam.den : Int) := by grind
  have hp_eq : 34 * p0.num = 9 * (p0.den : Int) := by
    by_cases hlt : 0 < 9 * (p0.den : Int) - 34 * p0.num
    · have := int_mul_pos (by omega : 0 < 27 * (9 * (p0.den : Int) - 34 * p0.num)) hdL; omega
    · omega
  have hL_eq : 25 * Lam.num = 27 * (Lam.den : Int) := by
    have hpos34 : 0 < 34 * ((p0.den : Int) - p0.num) := by omega
    by_cases hlt : 0 < 25 * Lam.num - 27 * (Lam.den : Int)
    · have := int_mul_pos hlt hpos34; omega
    · omega
  dsimp only [qEq]
  exact ⟨by omega, by omega⟩
