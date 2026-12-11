-- Prove2me | solution 1 for SchattenCrouzeix.hyperbola_quadratic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:46:45.065431+00:00
-- url     : https://prove2.me/submissions/4bf6073d-2f17-49e8-803c-3aab89e6df81

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution (L M r p : Int)
    (hroot : L * L * (L * L) - L * L * (M * M) * ((1 + r * r) * (1 + r * r)) +
             2 * (L * L) * (r * r) + r * r * (r * r) = 0) :
    r * r * (L * L * (L * L) - L * L * (M * M) * ((1 + p) * (1 + p)) +
             2 * (L * L) * p + p * p) =
    (r * r - p) * (L * L * (L * L - M * M) + r * r * (L * L * (M * M) - 1) * p) := by
  let L2 := L * L
  let M2 := M * M
  let R2 := r * r
  have h1 : (1 + r * r) * (1 + r * r) = 1 + 2 * R2 + R2 * R2 := by
    change (1 + R2) * (1 + R2) = 1 + 2 * R2 + R2 * R2
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have h2 : (1 + p) * (1 + p) = 1 + 2 * p + p * p := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have hroot' : L2 * L2 - L2 * M2 - 2 * (L2 * M2) * R2 - L2 * M2 * (R2 * R2) +
                2 * L2 * R2 + R2 * R2 = 0 := by
    change L2 * L2 - L2 * M2 * ((1 + R2) * (1 + R2)) + 2 * L2 * R2 + R2 * R2 = 0 at hroot
    have h1' : (1 + R2) * (1 + R2) = 1 + 2 * R2 + R2 * R2 := h1
    rw [h1', Int.mul_add, Int.mul_add, Int.mul_one] at hroot
    have e : L2 * M2 * (2 * R2) = 2 * (L2 * M2) * R2 := by ac_rfl
    rw [e] at hroot
    omega
  -- Expand LHS: R2 * (L2*L2 - L2*M2 - 2*L2*M2*p - L2*M2*p^2 + 2*L2*p + p^2)
  change R2 * (L2 * L2 - L2 * M2 * ((1 + p) * (1 + p)) + 2 * L2 * p + p * p) =
         (R2 - p) * (L2 * (L2 - M2) + R2 * (L2 * M2 - 1) * p)
  rw [h2]
  have hl : R2 * (L2 * L2 - L2 * M2 * (1 + 2 * p + p * p) + 2 * L2 * p + p * p) =
      R2 * (L2 * L2) - R2 * (L2 * M2) - 2 * R2 * (L2 * M2) * p - R2 * (L2 * M2) * (p * p) +
      2 * R2 * L2 * p + R2 * (p * p) := by
    have hinner : L2 * M2 * (1 + 2 * p + p * p) =
        L2 * M2 + 2 * (L2 * M2) * p + L2 * M2 * (p * p) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one]
      have ea : L2 * M2 * (2 * p) = 2 * (L2 * M2) * p := by ac_rfl
      rw [ea]
    rw [hinner]
    rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_add]
    have e1 : R2 * (2 * (L2 * M2) * p) = 2 * R2 * (L2 * M2) * p := by ac_rfl
    have e2 : R2 * (L2 * M2 * (p * p)) = R2 * (L2 * M2) * (p * p) := by ac_rfl
    have e3 : R2 * (2 * L2 * p) = 2 * R2 * L2 * p := by ac_rfl
    rw [e1, e2, e3]
    omega
  have hr : (R2 - p) * (L2 * (L2 - M2) + R2 * (L2 * M2 - 1) * p) =
      R2 * (L2 * L2) - R2 * (L2 * M2) - L2 * L2 * p + L2 * M2 * p +
      R2 * R2 * (L2 * M2) * p - R2 * R2 * p - R2 * (L2 * M2) * (p * p) + R2 * (p * p) := by
    have ha : L2 * (L2 - M2) = L2 * L2 - L2 * M2 := Int.mul_sub _ _ _
    have hb : R2 * (L2 * M2 - 1) * p = R2 * (L2 * M2) * p - R2 * p := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
    rw [ha, hb, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have e1 : R2 * (R2 * (L2 * M2) * p) = R2 * R2 * (L2 * M2) * p := by ac_rfl
    have e2 : R2 * (R2 * p) = R2 * R2 * p := by ac_rfl
    have e3 : p * (L2 * L2) = L2 * L2 * p := Int.mul_comm _ _
    have e4 : p * (L2 * M2) = L2 * M2 * p := Int.mul_comm _ _
    have e5 : p * (R2 * (L2 * M2) * p) = R2 * (L2 * M2) * (p * p) := by ac_rfl
    have e6 : p * (R2 * p) = R2 * (p * p) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6]
    omega
  -- Multiply hroot' by p to eliminate the difference!
  have hp : (L2 * L2 - L2 * M2 - 2 * (L2 * M2) * R2 - L2 * M2 * (R2 * R2) +
             2 * L2 * R2 + R2 * R2) * p = 0 := by
    rw [hroot', Int.zero_mul]
  have hp_exp : L2 * L2 * p - L2 * M2 * p - 2 * R2 * (L2 * M2) * p -
                R2 * R2 * (L2 * M2) * p + 2 * R2 * L2 * p + R2 * R2 * p = 0 := by
    rw [Int.add_mul, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul] at hp
    have ea : 2 * (L2 * M2) * R2 * p = 2 * R2 * (L2 * M2) * p := by ac_rfl
    have eb : L2 * M2 * (R2 * R2) * p = R2 * R2 * (L2 * M2) * p := by ac_rfl
    have ec : 2 * L2 * R2 * p = 2 * R2 * L2 * p := by ac_rfl
    rw [ea, eb, ec] at hp
    exact hp
  rw [hl, hr]
  omega
