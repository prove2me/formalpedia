-- Prove2me | solution 1 for RleRelaxationV3.universal_weighted_mub4_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:59:37.623134+00:00
-- url     : https://prove2.me/submissions/ea63d2d1-cdee-4618-aca7-2f08a0296c21

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_c7.hex_65.Thm_RleRelaxationV3_int_mul_nn
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos
import Theorems.hex_28.hex_07.Thm_RleRelaxationV3_qLe_max_left
import Theorems.hex_2d.hex_7d.Thm_RleRelaxationV3_qLe_max_right
import Theorems.hex_a1.hex_ea.Thm_RleRelaxationV3_qLe_trans

open RleRelaxationV3

theorem solution (p0 p1 p2 p3 : Q)
    (hsum : qEq (qAdd (qAdd p0 p1) (qAdd p2 p3)) qOne) :
    let m := qMax (qMax p0 p1) (qMax p2 p3)
    qLe ⟨1, 4, by decide⟩ m ∧
    (qEq ⟨1, 4, by decide⟩ m →
      qEq p0 ⟨1, 4, by decide⟩ ∧ qEq p1 ⟨1, 4, by decide⟩ ∧
      qEq p2 ⟨1, 4, by decide⟩ ∧ qEq p3 ⟨1, 4, by decide⟩) := by
  intro m
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  have hm0 : qLe p0 m := qLe_trans (qLe_max_left _ _) (qLe_max_left _ _)
  have hm1 : qLe p1 m := qLe_trans (qLe_max_right _ _) (qLe_max_left _ _)
  have hm2 : qLe p2 m := qLe_trans (qLe_max_left _ _) (qLe_max_right _ _)
  have hm3 : qLe p3 m := qLe_trans (qLe_max_right _ _) (qLe_max_right _ _)
  have d0 := qDen_pos p0; have d1 := qDen_pos p1; have d2 := qDen_pos p2; have d3 := qDen_pos p3
  have d01 : 0 < (p0.den : Int) * (p1.den : Int) := int_mul_pos d0 d1
  have d23 : 0 < (p2.den : Int) * (p3.den : Int) := int_mul_pos d2 d3
  have d0123 : 0 < (p0.den : Int) * (p1.den : Int) * ((p2.den : Int) * (p3.den : Int)) := int_mul_pos d01 d23
  have hq0 : 0 ≤ (m.num * (p0.den : Int) - p0.num * (m.den : Int)) * ((p1.den : Int) * ((p2.den : Int) * (p3.den : Int))) :=
    int_mul_nn (by dsimp only [qLe] at hm0; omega) (int_mul_nn (Int.le_of_lt d1) (Int.le_of_lt d23))
  have hq1 : 0 ≤ (m.num * (p1.den : Int) - p1.num * (m.den : Int)) * ((p0.den : Int) * ((p2.den : Int) * (p3.den : Int))) :=
    int_mul_nn (by dsimp only [qLe] at hm1; omega) (int_mul_nn (Int.le_of_lt d0) (Int.le_of_lt d23))
  have hq2 : 0 ≤ (m.num * (p2.den : Int) - p2.num * (m.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p3.den : Int)) :=
    int_mul_nn (by dsimp only [qLe] at hm2; omega) (int_mul_nn (Int.le_of_lt d01) (Int.le_of_lt d3))
  have hq3 : 0 ≤ (m.num * (p3.den : Int) - p3.num * (m.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) :=
    int_mul_nn (by dsimp only [qLe] at hm3; omega) (int_mul_nn (Int.le_of_lt d01) (Int.le_of_lt d2))
  dsimp only [qEq, qAdd, qOne] at hsum
  simp only [Int.natCast_mul, h1c] at hsum
  have hid_sum :
      (m.num * (p0.den : Int) - p0.num * (m.den : Int)) * ((p1.den : Int) * ((p2.den : Int) * (p3.den : Int))) +
      (m.num * (p1.den : Int) - p1.num * (m.den : Int)) * ((p0.den : Int) * ((p2.den : Int) * (p3.den : Int))) +
      (m.num * (p2.den : Int) - p2.num * (m.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p3.den : Int)) +
      (m.num * (p3.den : Int) - p3.num * (m.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) =
      (4 * m.num - (m.den : Int)) * ((p0.den : Int) * (p1.den : Int) * ((p2.den : Int) * (p3.den : Int))) := by grind
  constructor
  · dsimp only [qLe]
    have h4m : 0 ≤ (4 * m.num - (m.den : Int)) * ((p0.den : Int) * (p1.den : Int) * ((p2.den : Int) * (p3.den : Int))) := by omega
    have h4m' : 0 * ((p0.den : Int) * (p1.den : Int) * ((p2.den : Int) * (p3.den : Int))) ≤
                (4 * m.num - (m.den : Int)) * ((p0.den : Int) * (p1.den : Int) * ((p2.den : Int) * (p3.den : Int))) := by
      rw [Int.zero_mul]; exact h4m
    have := Int.le_of_mul_le_mul_right h4m' d0123
    omega
  · intro heq
    have hle0 : qLe p0 ⟨1, 4, by decide⟩ := qLe_trans hm0 (by dsimp only [qEq, qLe] at heq ⊢; omega)
    have hle1 : qLe p1 ⟨1, 4, by decide⟩ := qLe_trans hm1 (by dsimp only [qEq, qLe] at heq ⊢; omega)
    have hle2 : qLe p2 ⟨1, 4, by decide⟩ := qLe_trans hm2 (by dsimp only [qEq, qLe] at heq ⊢; omega)
    have hle3 : qLe p3 ⟨1, 4, by decide⟩ := qLe_trans hm3 (by dsimp only [qEq, qLe] at heq ⊢; omega)
    have h0 : 4 * p0.num ≤ (p0.den : Int) := by dsimp only [qLe] at hle0; omega
    have h1 : 4 * p1.num ≤ (p1.den : Int) := by dsimp only [qLe] at hle1; omega
    have h2 : 4 * p2.num ≤ (p2.den : Int) := by dsimp only [qLe] at hle2; omega
    have h3 : 4 * p3.num ≤ (p3.den : Int) := by dsimp only [qLe] at hle3; omega
    have g0 : 0 ≤ ((p0.den : Int) - 4 * p0.num) * ((p1.den : Int) * ((p2.den : Int) * (p3.den : Int))) :=
      int_mul_nn (by omega) (int_mul_nn (Int.le_of_lt d1) (Int.le_of_lt d23))
    have g1 : 0 ≤ ((p1.den : Int) - 4 * p1.num) * ((p0.den : Int) * ((p2.den : Int) * (p3.den : Int))) :=
      int_mul_nn (by omega) (int_mul_nn (Int.le_of_lt d0) (Int.le_of_lt d23))
    have g2 : 0 ≤ ((p2.den : Int) - 4 * p2.num) * ((p0.den : Int) * (p1.den : Int) * (p3.den : Int)) :=
      int_mul_nn (by omega) (int_mul_nn (Int.le_of_lt d01) (Int.le_of_lt d3))
    have g3 : 0 ≤ ((p3.den : Int) - 4 * p3.num) * ((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) :=
      int_mul_nn (by omega) (int_mul_nn (Int.le_of_lt d01) (Int.le_of_lt d2))
    have hsum_g :
        ((p0.den : Int) - 4 * p0.num) * ((p1.den : Int) * ((p2.den : Int) * (p3.den : Int))) +
        ((p1.den : Int) - 4 * p1.num) * ((p0.den : Int) * ((p2.den : Int) * (p3.den : Int))) +
        ((p2.den : Int) - 4 * p2.num) * ((p0.den : Int) * (p1.den : Int) * (p3.den : Int)) +
        ((p3.den : Int) - 4 * p3.num) * ((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) = 0 := by grind
    dsimp only [qEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hlt : 0 < (p0.den : Int) - 4 * p0.num
      · have := int_mul_pos hlt (int_mul_pos d1 d23); omega
      · omega
    · by_cases hlt : 0 < (p1.den : Int) - 4 * p1.num
      · have := int_mul_pos hlt (int_mul_pos d0 d23); omega
      · omega
    · by_cases hlt : 0 < (p2.den : Int) - 4 * p2.num
      · have := int_mul_pos hlt (int_mul_pos d01 d3); omega
      · omega
    · by_cases hlt : 0 < (p3.den : Int) - 4 * p3.num
      · have := int_mul_pos hlt (int_mul_pos d01 d2); omega
      · omega
