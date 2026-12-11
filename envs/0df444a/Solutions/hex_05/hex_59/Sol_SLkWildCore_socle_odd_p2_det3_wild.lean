-- Prove2me | solution 1 for SLkWildCore.socle_odd_p2_det3_wild
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:22:57.579628+00:00
-- url     : https://prove2.me/submissions/5e033879-ea07-447f-a69d-074936c5ca93

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (p : Int) (hp : p ≥ 3) (hodd : p % 2 = 1)
    (s : Int) (hs : s = 1 ∨ s = -1) :
    det3 p s p (-s) p s p (-s) p % (p * p) = (4 * p) % (p * p) ∧ (4 * p) % (p * p) ≠ 0 := by
  have hd : det3 p s p (-s) p s p (-s) p = 4 * p := by
    unfold det3
    rcases hs with rfl | rfl
    · have h1 : p * (p * p - 1 * -1) = p * (p * p) + p := by
        have : p * p - (1 : Int) * -1 = p * p + 1 := by omega
        rw [this, Int.mul_add, Int.mul_one]
      have h2 : (1 : Int) * (-1 * p - 1 * p) = -(2 * p) := by omega
      have h3 : p * (-1 * -1 - p * p) = p - p * (p * p) := by
        have : (-1 : Int) * -1 - p * p = 1 - p * p := by omega
        rw [this, Int.mul_sub, Int.mul_one]
      rw [h1, h2, h3]
      omega
    · have h1 : p * (p * p - -1 * - -1) = p * (p * p) + p := by
        have : p * p - (-1 : Int) * - -1 = p * p + 1 := by omega
        rw [this, Int.mul_add, Int.mul_one]
      have h2 : (-1 : Int) * (- -1 * p - -1 * p) = -(2 * p) := by omega
      have h3 : p * (- -1 * - -1 - p * p) = p - p * (p * p) := by
        have : (- -1 : Int) * - -1 - p * p = 1 - p * p := by omega
        rw [this, Int.mul_sub, Int.mul_one]
      rw [h1, h2, h3]
      omega
  have hmod : det3 p s p (-s) p s p (-s) p % (p * p) = (4 * p) % (p * p) := by
    rw [hd]
  refine ⟨hmod, ?_⟩
  intro hzero
  have hdiv : p * p ∣ 4 * p := Int.dvd_of_emod_eq_zero hzero
  rcases hdiv with ⟨q, hq⟩
  have hp0 : p ≠ 0 := by omega
  have hq4 : 4 = p * q := by
    have : p * 4 = p * (p * q) := by
      calc p * 4 = 4 * p := Int.mul_comm p 4
        _ = (p * p) * q := hq
        _ = p * (p * q) := Int.mul_assoc p p q
    exact Int.eq_of_mul_eq_mul_left hp0 this
  have h4mod : (4 : Int) % p = 0 := by
    rw [hq4, Int.mul_emod_right]
  have hlt : p ≥ 5 ∨ p = 3 := by omega
  rcases hlt with hp5 | rfl
  · have : (4 : Int) % p = 4 := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · omega
