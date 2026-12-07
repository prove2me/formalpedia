-- Prove2me | solution 1 for Antidistinguishability.n4_circulant_modulus_step1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:48:16.758861+00:00
-- url     : https://prove2.me/submissions/5ce08405-cb2e-4c31-92b8-85e2b17de7d8

namespace Antidistinguishability

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

private theorem sq_one_t_t2 (t : Int) :
    (1 + t + t * t) * (1 + t + t * t)
      = 1 + 2 * t + 3 * (t * t) + 2 * (t * t * t) + t * t * t * t := by
  rw [int_sq_add (1 + t) (t * t), int_sq_add 1 t]
  have e1 : 1 * t = t := Int.one_mul _
  have e3 : (1 + t) * (t * t) = t * t + t * t * t := by
    rw [Int.add_mul, Int.one_mul]
    have : t * (t * t) = t * t * t := by ac_rfl
    rw [this]
  have e4 : (t * t) * (t * t) = t * t * t * t := by ac_rfl
  rw [e1, e3, e4]
  simp only [Int.mul_add]
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (t : Int) :
    3 * ((1 + 2 * t) * (1 + 2 * t) + 1) - 4 * ((1 + t + t * t) * (1 + t + t * t))
      = -2 * (2 * (t * t * t * t) + 4 * (t * t * t) - 2 * t - 1) := by
  rw [int_sq_add 1 (2 * t)]
  have h2t : (2 * t) * (2 * t) = 4 * (t * t) := by
    calc (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
      _ = 4 * (t * t) := rfl
  have h12t : 1 * (2 * t) = 2 * t := Int.one_mul _
  rw [h2t, h12t, sq_one_t_t2]
  simp only [Int.mul_add, Int.mul_sub]
  omega
