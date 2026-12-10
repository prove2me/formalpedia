-- Prove2me | solution 1 for QuantumMolecularMotors.T18_pietzonka_seifert_window_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:17:09.900704+00:00
-- url     : https://prove2.me/submissions/2c064f62-70ba-497a-86ba-a905e7a36029

theorem solution (A d : Int) :
    3 * (A * (A * A + d * d) + 2 * (A * A - d * d)) - 4 * A * (A * A + d * d)
      = (A * A) * (6 - A) - (d * d) * (6 + A) := by
  rw [Int.mul_add, Int.mul_sub (A * A) 6 A, Int.mul_add (d * d) 6 A,
      Int.mul_add A (A * A) (d * d), Int.mul_sub 2 (A * A) (d * d)]
  have h1 : 3 * (A * (A * A) + A * (d * d)) = 3 * (A * (A * A)) + 3 * (A * (d * d)) := Int.mul_add 3 _ _
  have h2 : 3 * (2 * (A * A) - 2 * (d * d)) = 6 * (A * A) - 6 * (d * d) := by
    rw [Int.mul_sub, ← Int.mul_assoc 3 2 (A * A), ← Int.mul_assoc 3 2 (d * d)]; rfl
  have h3 : 4 * A * (A * A + d * d) = 4 * (A * (A * A)) + 4 * (A * (d * d)) := by
    rw [Int.mul_assoc 4 A (A * A + d * d), Int.mul_add A (A * A) (d * d), Int.mul_add 4]
  have h4 : (A * A) * 6 = 6 * (A * A) := Int.mul_comm (A * A) 6
  have h5 : (A * A) * A = A * (A * A) := Int.mul_comm (A * A) A
  have h6 : (d * d) * 6 = 6 * (d * d) := Int.mul_comm (d * d) 6
  have h7 : (d * d) * A = A * (d * d) := Int.mul_comm (d * d) A
  omega
