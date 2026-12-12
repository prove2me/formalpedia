-- Prove2me | solution 1 for RleRelaxationV3.torus_region_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:58:31.596755+00:00
-- url     : https://prove2.me/submissions/cb9bab0f-79f3-464c-9b4d-85bc196edfd8

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_c7.hex_65.Thm_RleRelaxationV3_int_mul_nn
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos

open RleRelaxationV3

theorem solution (u v : Q)
    (hu0 : qLe ⟨16, 25, by decide⟩ u) (hu1 : qLe u ⟨7, 10, by decide⟩)
    (hv0 : qLe ⟨-2, 5, by decide⟩ v) (hv1 : qLe v ⟨-1, 5, by decide⟩) :
    qLe ⟨2, 25, by decide⟩ (qNeg (k2dPoly u v)) ∧
    (qEq ⟨2, 25, by decide⟩ (qNeg (k2dPoly u v)) →
      qEq u ⟨7, 10, by decide⟩ ∧ qEq v ⟨-2, 5, by decide⟩) := by
  have hdu := qDen_pos u
  have hdv := qDen_pos v
  have hdu_nn := Int.le_of_lt hdu
  have hdv_nn := Int.le_of_lt hdv
  have hu_lo : 0 ≤ 25 * u.num - 16 * (u.den : Int) := by dsimp only [qLe] at hu0; omega
  have hu_hi : 0 ≤ 7 * (u.den : Int) - 10 * u.num := by dsimp only [qLe] at hu1; omega
  have hv_lo : 0 ≤ 5 * v.num + 2 * (v.den : Int) := by dsimp only [qLe] at hv0; omega
  have hv_hi : 0 ≤ -(v.den : Int) - 5 * v.num := by dsimp only [qLe] at hv1; omega
  let du := 7 * (u.den : Int) - 10 * u.num
  let dv := 5 * v.num + 2 * (v.den : Int)
  let bv := -(v.den : Int) - 5 * v.num
  let lu := 25 * u.num - 16 * (u.den : Int)
  have hT1 : 0 ≤ 75 * du * ((v.den : Int) * (v.den : Int)) :=
    int_mul_nn (by omega) (int_mul_nn hdv_nn hdv_nn)
  have hT2 : 0 ≤ 40 * dv * ((u.den : Int) * (v.den : Int)) :=
    int_mul_nn (by omega) (int_mul_nn hdu_nn hdv_nn)
  have hT3 : 0 ≤ 50 * (dv * bv) * (u.den : Int) :=
    int_mul_nn (int_mul_nn (by omega) (int_mul_nn hv_lo hv_hi)) hdu_nn
  have hT4 : 0 ≤ 40 * (lu * dv) * (v.den : Int) :=
    int_mul_nn (int_mul_nn (by omega) (int_mul_nn hu_lo hv_lo)) hdv_nn
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  have hid :
      25 * (-(((u.den : Int) - 2 * u.num) * ((v.den : Int) * (v.den : Int)) +
              (6 * (u.den : Int) - 8 * u.num) * (v.num * (v.den : Int)) +
              2 * (u.den : Int) * (v.num * v.num)) * 25 -
            2 * (3 * ((u.den : Int) * ((v.den : Int) * (v.den : Int))))) =
      75 * du * ((v.den : Int) * (v.den : Int)) +
      40 * dv * ((u.den : Int) * (v.den : Int)) +
      50 * (dv * bv) * (u.den : Int) +
      40 * (lu * dv) * (v.den : Int) := by grind
  constructor
  · dsimp only [qLe, qNeg, k2dPoly]
    simp only [Int.natCast_mul, h3c]
    omega
  · intro heq
    dsimp only [qEq, qNeg, k2dPoly] at heq ⊢
    simp only [Int.natCast_mul, h3c] at heq
    have hdv2_pos : 0 < (v.den : Int) * (v.den : Int) := int_mul_pos hdv hdv
    have hdu0 : du = 0 := by
      by_cases hgt : 0 < du
      · have := int_mul_pos (by omega : 0 < 75 * du) hdv2_pos; omega
      · omega
    have hdv0 : dv = 0 := by
      by_cases hgt : 0 < dv
      · have := int_mul_pos (by omega : 0 < 40 * dv) (int_mul_pos hdu hdv); omega
      · omega
    exact ⟨by omega, by omega⟩
