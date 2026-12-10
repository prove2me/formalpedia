-- Prove2me | solution 1 for QuantumMolecularMotors.T21_ps_window_peak_derivative_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:17:54.032965+00:00
-- url     : https://prove2.me/submissions/e7a86813-2cbf-41e4-917c-477106547e6f

theorem solution (A : Int) :
    (12 * A - 3 * (A * A)) * (6 + A) - (A * A) * (6 - A)
      = -(2 * A * (A * A + 6 * A - 36)) := by
  rw [Int.sub_mul, Int.mul_add (12 * A) 6 A, Int.mul_add (3 * (A * A)) 6 A,
      Int.mul_sub (A * A) 6 A, Int.mul_sub (2 * A), Int.mul_add (2 * A)]
  have a1 : 12 * A * 6 = 72 * A := by rw [Int.mul_comm (12 * A) 6, ← Int.mul_assoc]; rfl
  have a2 : 12 * A * A = 12 * (A * A) := Int.mul_assoc 12 A A
  have a3 : 3 * (A * A) * 6 = 18 * (A * A) := by rw [Int.mul_comm (3 * (A * A)) 6, ← Int.mul_assoc]; rfl
  have a4 : 3 * (A * A) * A = 3 * (A * A * A) := Int.mul_assoc 3 (A * A) A
  have a5 : A * A * 6 = 6 * (A * A) := Int.mul_comm (A * A) 6
  have a6 : 2 * A * (A * A) = 2 * (A * A * A) := by
    rw [Int.mul_assoc 2 A (A * A), ← Int.mul_assoc A A A]
  have a7 : 2 * A * (6 * A) = 12 * (A * A) := by
    rw [Int.mul_assoc 2 A (6 * A), Int.mul_left_comm A 6 A, ← Int.mul_assoc 2 6 (A * A)]; rfl
  have a8 : 2 * A * 36 = 72 * A := by rw [Int.mul_comm (2 * A) 36, ← Int.mul_assoc]; rfl
  omega
