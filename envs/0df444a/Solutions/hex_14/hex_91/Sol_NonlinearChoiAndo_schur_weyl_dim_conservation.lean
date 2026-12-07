-- Prove2me | solution 1 for NonlinearChoiAndo.schur_weyl_dim_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:18:54.286967+00:00
-- url     : https://prove2.me/submissions/5b310c06-f909-4d61-8c3a-5a51aba9cac3

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (n : Nat) (hn : 2 ≤ n) :
    n * (n - 1) * (n + 2) + n * (n - 2) * (n + 1) + 4 * n = 2 * (n * (n * n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  have c1 : m * 2 = 2 * m := Nat.mul_comm m 2
  have c2 : m * (m * 2) = 2 * (m * m) := by rw [c1, Nat.mul_left_comm]
  have c3 : m * (2 * m) = 2 * (m * m) := Nat.mul_left_comm m 2 m
  have eA : (m + 2) * (m + 1) * (m + 2 + 2) = m * (m * m) + 7 * (m * m) + 14 * m + 8 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    rw [c2, c1]; omega
  have eB : (m + 2) * m * (m + 2 + 1) = m * (m * m) + 5 * (m * m) + 6 * m := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    rw [c2, c1]; omega
  have eC : 2 * ((m + 2) * ((m + 2) * (m + 2))) = 2 * (m * (m * m)) + 12 * (m * m) + 24 * m + 16 := by
    simp only [Nat.mul_add, Nat.add_mul]
    rw [c3, c2, c1]; omega
  rw [eA, eB, eC]; omega
