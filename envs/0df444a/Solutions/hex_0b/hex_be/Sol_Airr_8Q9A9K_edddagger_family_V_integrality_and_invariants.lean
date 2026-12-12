-- Prove2me | solution 1 for Airr_8Q9A9K.edddagger_family_V_integrality_and_invariants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:25:04.338307+00:00
-- url     : https://prove2.me/submissions/7e9b9c23-82de-4be8-9b84-73260909517b

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_4b.hex_2d.Thm_Airr_8Q9A9K_cube_lin1
import Theorems.hex_44.hex_47.Thm_Airr_8Q9A9K_famV_div16
import Theorems.hex_f6.hex_80.Thm_Airr_8Q9A9K_famV_div27
import Theorems.hex_29.hex_68.Thm_Airr_8Q9A9K_famV_div3
import Theorems.hex_73.hex_99.Thm_Airr_8Q9A9K_famV_div64
import Theorems.hex_9f.hex_d0.Thm_Airr_8Q9A9K_mul_c_cube
import Theorems.hex_c3.hex_ac.Thm_Airr_8Q9A9K_mul_c_sq
import Theorems.hex_72.hex_7c.Thm_Airr_8Q9A9K_sq_lin2

open Airr_8Q9A9K

theorem solution
    (x y z64 z27 : Int) (hy_odd : y % 2 = 1) (hy3 : ¬(3 ∣ y))
    (heq64 : x ^ 3 + y ^ 4 = 64 * z64) (heq27 : x ^ 3 + y ^ 4 = 27 * z27) :
    48 ∣ (x + 1) ∧ 1728 ∣ (3 * x + 2 * y ^ 2 + 1) ∧
    (∀ a4 a6 : Int, 48 * a4 = x + 1 → 1728 * a6 = 3 * x + 2 * y ^ 2 + 1 →
      let b2 := (1 : Int)
      let b4 := 2 * a4
      let b6 := 4 * a6
      let b8 := a6 - a4 ^ 2
      let c4 := b2 ^ 2 - 24 * b4
      let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
      let Δ := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
      c4 = -x ∧ c6 = -y ^ 2 ∧ 1728 * Δ = -(x ^ 3 + y ^ 4)) := by
  have h16 := famV_div16 x y z64 hy_odd heq64
  have h3 := famV_div3 x y z27 hy3 heq27
  have h64 := famV_div64 x y z64 hy_odd heq64
  have h27 := famV_div27 x y z27 hy3 heq27
  refine ⟨⟨(x + 1) / 48, by omega⟩, ⟨(3 * x + 2 * y ^ 2 + 1) / 1728, by omega⟩, ?_⟩
  intro a4 a6 ha4 ha6
  refine ⟨by omega, by omega, ?_⟩
  have h1728 :
      1728 * (-(1 : Int) ^ 2 * (a6 - a4 ^ 2) - 8 * (2 * a4) ^ 3 -
              27 * (4 * a6) ^ 2 + 9 * 1 * (2 * a4) * (4 * a6)) =
      (1 + (-48) * a4) ^ 3 - (-1 + 72 * a4 + (-864) * a6) ^ 2 := by
    have hc4_exp := cube_lin1 1 (-48) a4
    have hc6_exp := sq_lin2 (-1) 72 (-864) a4 a6
    have h2u3 := mul_c_cube 2 a4
    have h4v2 : (4 * a6) ^ 2 = 16 * (a6 * a6) := by
      rw [Int.pow_succ, Int.pow_one, mul_c_sq 4 a6]; rfl
    have hu2 : a4 ^ 2 = a4 * a4 := by rw [Int.pow_succ, Int.pow_one]
    have huv : 9 * 1 * (2 * a4) * (4 * a6) = 72 * (a4 * a6) := by
      have h91 : (9 : Int) * 1 = 9 := rfl
      rw [h91, Int.mul_assoc 9 (2 * a4) (4 * a6)]
      have hmid : (2 * a4) * (4 * a6) = 8 * (a4 * a6) := by
        rw [Int.mul_assoc 2 a4 (4 * a6), ← Int.mul_assoc a4 4 a6, Int.mul_comm a4 4,
            Int.mul_assoc 4 a4 a6, ← Int.mul_assoc 2 4 (a4 * a6)]
        rfl
      rw [hmid, ← Int.mul_assoc 9 8 (a4 * a6)]
      rfl
    rw [hc4_exp, hc6_exp, h2u3, h4v2, hu2, huv]
    omega
  have hc4_eq : 1 + (-48) * a4 = -x := by omega
  have hc6_eq : -1 + 72 * a4 + (-864) * a6 = -y ^ 2 := by omega
  rw [hc4_eq, hc6_eq] at h1728
  have hpow3 : (-x) ^ 3 = -(x ^ 3) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_succ, Int.pow_one]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hpow2 : (-y ^ 2) ^ 2 = y ^ 4 := by
    rw [Int.pow_succ, Int.pow_one]
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    exact (Int.pow_add y 2 2).symm
  rw [hpow3, hpow2] at h1728
  omega
