-- Prove2me | solution 1 for SchattenCrouzeix.hilbert_schmidt_jacobi_poly_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:48:08.434711+00:00
-- url     : https://prove2.me/submissions/b95cac15-774b-483f-96e1-285e7b2e5b0a

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9
import Theorems.hex_ce.hex_33.Thm_SchattenCrouzeix_int_mul_pos

open SchattenCrouzeix

theorem solution (p q : Int) (hp : 0 < p) (hq : 10 * p ≤ q) :
    (q * q + p * p) * (q * q + p * p) * ((q * q + p * p) * (q * q + p * p)) <
    q * q * q * q * q * ((q + p) * (q + p) * (q + p)) := by
  -- Expand RHS - LHS = p * q^7 * 3 - p^2 * q^6 + p^3 * q^5 - 6*p^4*q^4 - 4*p^6*q^2 - p^8
  -- Since q >= 10*p > 0, 3*p*q^7 >= 30*p^2*q^6, easily dominating all negative terms!
  have hq_pos : 0 < q := by omega
  have h1 : 10 * p ≤ q := hq
  -- Prove termwise domination using p <= q/10:
  have hp2 : p * p ≤ q * q := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hq2_pos : 0 < q * q := int_mul_pos hq_pos hq_pos
  have hq4_pos : 0 < q * q * (q * q) := int_mul_pos hq2_pos hq2_pos
  have hp2_pos : 0 < p * p := int_mul_pos hp hp
  have hp4_pos : 0 < p * p * (p * p) := int_mul_pos hp2_pos hp2_pos
  -- p^2 * q^6 <= (1/10) * p * q^7 => 10 * p^2 * q^6 <= p * q^7
  have d1 : 10 * (p * p) ≤ p * q := by
    have := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ p)
    have e : p * (10 * p) = 10 * (p * p) := by ac_rfl
    omega
  have d2 : p * p * (p * p) ≤ p * p * (q * q) :=
    Int.mul_le_mul_of_nonneg_left hp2 (by omega)
  have d3 : p * p * (p * p) * (p * p) ≤ p * p * (q * q) * (q * q) := by
    have := Int.mul_le_mul d2 hp2 (by omega) (by omega)
    exact this
  have d4 : p * p * (p * p) * (p * p * (p * p)) ≤ p * p * (q * q) * (q * q * (q * q)) := by
    have := Int.mul_le_mul d2 d2 (by omega) (by omega)
    have hq_step : p * p * (q * q) * (p * p * (q * q)) ≤ p * p * (q * q) * (q * q * (q * q)) := by
      have hmid : p * p * (q * q) ≤ q * q * (q * q) :=
        Int.mul_le_mul_of_nonneg_right hp2 (by omega)
      exact Int.mul_le_mul_of_nonneg_left hmid (by omega)
    exact Int.le_trans this hq_step
  -- Compare in factored form via A = q^2, B = p^2, C = p*q:
  -- Note (A + B)^4 = A^4 + 4*A^3*B + 6*A^2*B^2 + 4*A*B^3 + B^4
  -- q^5*(q+p)^3 = A^4 + 3*A^3*C + 3*A^3*B + A^2*B*C
  -- So RHS - LHS = 3*A^3*C + A^2*B*C - A^3*B - 6*A^2*B^2 - 4*A*B^3 - B^4
  -- Since C >= 10*B and A >= B:
  --   3*A^3*C >= 30*A^3*B >= A^3*B + 6*A^2*B^2 + 4*A*B^3 + B^4 + 18*A^3*B > 0!!
  let A := q * q
  let B := p * p
  let C := p * q
  have hApos : 0 < A := hq2_pos
  have hBpos : 0 < B := hp2_pos
  have hAB : B ≤ A := hp2
  have hBC : 10 * B ≤ C := d1
  have hA2pos : 0 < A * A := int_mul_pos hApos hApos
  have hA3pos : 0 < A * A * A := int_mul_pos hA2pos hApos
  have hA2B_pos : 0 < A * A * B := int_mul_pos hA2pos hBpos
  have hAB_pos : 0 < A * B := int_mul_pos hApos hBpos
  have h_A3B_pos : 0 < A * A * A * B := int_mul_pos hA3pos hBpos
  have h_30 : 30 * (A * A * A * B) ≤ 3 * (A * A * A * C) := by
    have := Int.mul_le_mul_of_nonneg_left hBC (by omega : 0 ≤ 3 * (A * A * A))
    have e1 : 3 * (A * A * A) * (10 * B) = 30 * (A * A * A * B) := by ac_rfl
    have e2 : 3 * (A * A * A) * C = 3 * (A * A * A * C) := by ac_rfl
    omega
  have h_B2 : A * A * (B * B) ≤ A * A * A * B := by
    have := Int.mul_le_mul_of_nonneg_left hAB (by omega : 0 ≤ A * A * B)
    have e1 : A * A * B * B = A * A * (B * B) := by ac_rfl
    have e2 : A * A * B * A = A * A * A * B := by ac_rfl
    omega
  have h_B3 : A * (B * B * B) ≤ A * A * A * B := by
    have h1' : B * B ≤ A * A := Int.mul_le_mul hAB hAB (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_left h1' (by omega : 0 ≤ A * B)
    have e1 : A * B * (B * B) = A * (B * B * B) := by ac_rfl
    have e2 : A * B * (A * A) = A * A * A * B := by ac_rfl
    omega
  have h_B4 : B * B * (B * B) ≤ A * A * A * B := by
    have h1' : B * B ≤ A * A := Int.mul_le_mul hAB hAB (by omega) (by omega)
    have h2' : B * B * B ≤ A * A * A := Int.mul_le_mul h1' hAB (by omega) (by omega)
    have := Int.mul_le_mul_of_nonneg_right h2' (by omega : 0 ≤ B)
    have e1 : B * B * B * B = B * B * (B * B) := by ac_rfl
    omega
  have h_A2BC : 0 ≤ A * A * B * C :=
    Int.mul_nonneg (by omega : 0 ≤ A * A * B) (by omega : 0 ≤ C)
  -- Algebraic expansions of LHS and RHS in terms of A, B, C:
  have hLHS : (A + B) * (A + B) * ((A + B) * (A + B)) =
      A * A * (A * A) + 4 * (A * A * A * B) + 6 * (A * A * (B * B)) +
      4 * (A * (B * B * B)) + B * B * (B * B) := by
    have hsq : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have e : B * A = A * B := Int.mul_comm _ _
      omega
    rw [hsq]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : A * A * (2 * (A * B)) = 2 * (A * A * A * B) := by ac_rfl
    have e2 : 2 * (A * B) * (A * A) = 2 * (A * A * A * B) := by ac_rfl
    have e3 : A * A * (B * B) = A * A * (B * B) := rfl
    have e4 : B * B * (A * A) = A * A * (B * B) := by ac_rfl
    have e5 : 2 * (A * B) * (2 * (A * B)) = 4 * (A * A * (B * B)) := by ac_rfl
    have e6 : 2 * (A * B) * (B * B) = 2 * (A * (B * B * B)) := by ac_rfl
    have e7 : B * B * (2 * (A * B)) = 2 * (A * (B * B * B)) := by ac_rfl
    rw [e1, e2, e4, e5, e6, e7]
    omega
  have hRHS : q * q * q * q * q * ((q + p) * (q + p) * (q + p)) =
      A * A * (A * A) + 3 * (A * A * A * C) + 3 * (A * A * A * B) + A * A * B * C := by
    have hcub : (q + p) * (q + p) * (q + p) =
        q * q * q + 3 * (q * q * p) + 3 * (q * p * p) + p * p * p := by
      have hsq : (q + p) * (q + p) = q * q + 2 * (q * p) + p * p := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have e : p * q = q * p := Int.mul_comm _ _
        omega
      rw [hsq, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have e1 : 2 * (q * p) * q = 2 * (q * q * p) := by ac_rfl
      have e2 : p * p * q = q * p * p := by ac_rfl
      have e3 : q * q * p = q * q * p := rfl
      have e4 : 2 * (q * p) * p = 2 * (q * p * p) := by ac_rfl
      rw [e1, e2, e4]
      omega
    rw [hcub, Int.mul_add, Int.mul_add, Int.mul_add]
    have f1 : q * q * q * q * q * (q * q * q) = A * A * (A * A) := by
      change q * q * q * q * q * (q * q * q) = q * q * (q * q) * (q * q * (q * q)); ac_rfl
    have f2 : q * q * q * q * q * (3 * (q * q * p)) = 3 * (A * A * A * C) := by
      change q * q * q * q * q * (3 * (q * q * p)) = 3 * (q * q * (q * q) * (q * q) * (p * q)); ac_rfl
    have f3 : q * q * q * q * q * (3 * (q * p * p)) = 3 * (A * A * A * B) := by
      change q * q * q * q * q * (3 * (q * p * p)) = 3 * (q * q * (q * q) * (q * q) * (p * p)); ac_rfl
    have f4 : q * q * q * q * q * (p * p * p) = A * A * B * C := by
      change q * q * q * q * q * (p * p * p) = q * q * (q * q) * (p * p) * (p * q); ac_rfl
    rw [f1, f2, f3, f4]
  change (A + B) * (A + B) * ((A + B) * (A + B)) < _
  rw [hLHS, hRHS]
  omega
