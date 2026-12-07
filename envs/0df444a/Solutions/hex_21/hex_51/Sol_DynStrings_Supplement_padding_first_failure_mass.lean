-- Prove2me | solution 1 for DynStrings.Supplement.padding_first_failure_mass
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-07T19:21:43.405924+00:00
-- url     : https://prove2.me/submissions/3272d382-2891-412f-aec5-0e70181a165b

import Mathlib

open scoped ENNReal

private theorem paddingFirstFailure_sum (p q : ENNReal) (h : p + q = 1) (u : ℕ) :
    (∑ j ∈ Finset.range u, p ^ j * q) = 1 - p ^ u := by
  have total : (∑ j ∈ Finset.range u, p ^ j * q) + p ^ u = 1 := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Finset.sum_range_succ, add_assoc, pow_succ, ← mul_add, add_comm q p, h, mul_one]
      exact ih
  exact ENNReal.eq_sub_of_add_eq' (by simp) total

private theorem paddingFirstFailure_scale (R J D F : ℕ) (rPos : 0 < R) (jPos : 0 < J) :
    (1 / (R : ENNReal)) * ((1 / (J : ENNReal)) *
      ((↑(R * J * F) : ENNReal) / (D : ENNReal))) = (F : ENNReal) / (D : ENNReal) := by
  have rNe : (R : ENNReal) ≠ 0 := by exact_mod_cast rPos.ne'
  have jNe : (J : ENNReal) ≠ 0 := by exact_mod_cast jPos.ne'
  simp only [Nat.cast_mul, div_eq_mul_inv, one_mul]
  calc
    (R : ENNReal)⁻¹ * ((J : ENNReal)⁻¹ * ((R : ENNReal) * (J : ENNReal) * F * (D : ENNReal)⁻¹)) =
        ((R : ENNReal)⁻¹ * R) * ((J : ENNReal)⁻¹ * J) * (F * (D : ENNReal)⁻¹) := by ac_rfl
    _ = (F : ENNReal) * (D : ENNReal)⁻¹ := by
      rw [ENNReal.inv_mul_cancel rNe (ENNReal.natCast_ne_top R),
        ENNReal.inv_mul_cancel jNe (ENNReal.natCast_ne_top J), one_mul, one_mul]

/-- A short rare gate and a single uniform candidate encode the first failed
slot. Upon choosing slot j, the completion checks an amplified loss and j
ordinary survivals. Their disjoint masses sum to the exact padding loss. -/
theorem solution (R J D N u : ℕ) (rPos : 0 < R) (jPos : 0 < J)
    (dPos : 0 < D) (nFit : N ≤ D) :
    (1 / (R : ENNReal)) *
      (∑ j ∈ Finset.range u, (1 / (J : ENNReal)) *
        ((↑(R * J * (D - N)) : ENNReal) / D) * ((N : ENNReal) / D) ^ j) =
      1 - ((N : ENNReal) / D) ^ u := by
  rw [Finset.mul_sum]
  have each (j : ℕ) :
      (1 / (R : ENNReal)) * ((1 / (J : ENNReal)) *
        ((↑(R * J * (D - N)) : ENNReal) / D) * ((N : ENNReal) / D) ^ j) =
        ((N : ENNReal) / D) ^ j * ((↑(D - N) : ENNReal) / D) := by
    rw [← mul_assoc, paddingFirstFailure_scale R J D (D - N) rPos jPos, mul_comm]
  simp_rw [each]
  apply paddingFirstFailure_sum
  rw [ENNReal.div_add_div_same, ← Nat.cast_add, Nat.add_sub_of_le nFit]
  exact ENNReal.div_self (by exact_mod_cast dPos.ne') (ENNReal.natCast_ne_top D)

#print axioms solution
