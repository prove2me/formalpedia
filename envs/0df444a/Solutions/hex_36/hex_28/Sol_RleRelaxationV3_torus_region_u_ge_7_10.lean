-- Prove2me | solution 1 for RleRelaxationV3.torus_region_u_ge_7_10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:57:25.190042+00:00
-- url     : https://prove2.me/submissions/7c27dfb9-a606-4579-9b6a-942180853ad5

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_c7.hex_65.Thm_RleRelaxationV3_int_mul_nn
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos

open RleRelaxationV3

theorem solution (u : Q) (hu : qLe ⟨7, 10, by decide⟩ u) :
    qLe ⟨2, 25, by decide⟩ (qMul (qOfInt (-2)) (s0Poly u)) ∧
    (qEq ⟨2, 25, by decide⟩ (qMul (qOfInt (-2)) (s0Poly u)) → qEq u ⟨7, 10, by decide⟩) := by
  have hd := qDen_pos u
  have hu' : 7 * (u.den : Int) ≤ 10 * u.num := by dsimp only [qLe] at hu; omega
  have h1 : 0 ≤ 10 * u.num - 7 * (u.den : Int) := by omega
  have h2 : 0 < 5 * u.num + (u.den : Int) := by omega
  have hprod := int_mul_nn h1 (Int.le_of_lt h2)
  have h1c : ((1 : Nat) : Int) = 1 := rfl
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  have hid :
      -2 * ((u.den : Int) * (u.den : Int) + 4 * u.num * (u.den : Int) - 8 * (u.num * u.num)) * 25 -
      2 * (1 * (3 * ((u.den : Int) * (u.den : Int)))) =
      8 * ((10 * u.num - 7 * (u.den : Int)) * (5 * u.num + (u.den : Int))) := by grind
  constructor
  · dsimp only [qLe, s0Poly, qOfInt, qMul]
    simp only [Int.natCast_mul, h1c, h3c]
    omega
  · intro heq
    dsimp only [qEq, s0Poly, qOfInt, qMul] at heq ⊢
    simp only [Int.natCast_mul, h1c, h3c] at heq
    by_cases hgt1 : 0 < 10 * u.num - 7 * (u.den : Int)
    · have := int_mul_pos hgt1 h2; omega
    · omega
