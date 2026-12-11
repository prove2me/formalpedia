-- Prove2me | solution 2 for QuantumAllostery.T07_am_gm_exact_peak_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:14:48.522469+00:00
-- url     : https://prove2.me/submissions/c77a6e63-ae8d-4745-b24a-0e3830008b19

theorem solution (x a b s : Int) (hs : s * s = a * b) :
    (a + x) * (b + x) - x * (a + b + 2 * s) = (x - s) * (x - s) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h1 : a * x = x * a := by ac_rfl
  have h2 : b * x = x * b := by ac_rfl
  have h3 : x * b = x * b := rfl
  have h4 : s * x = x * s := by ac_rfl
  have h5 : x * (2 * s) = 2 * (x * s) := by ac_rfl
  rw [hs, h1, h4, h5]
  omega
