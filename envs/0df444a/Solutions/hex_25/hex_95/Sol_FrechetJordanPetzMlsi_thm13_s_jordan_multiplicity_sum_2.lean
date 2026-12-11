-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm13_s_jordan_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:39:01.303661+00:00
-- url     : https://prove2.me/submissions/288e6f35-c813-403e-9855-f48460f72aa9

theorem solution (N : Int) (hN : N >= 3) :
    2 + 4 * (N - 2) + (N * N - 4 * N + 5) = N * N - 1 /\
    N * N - 4 * N + 5 = (N - 2) * (N - 2) + 1 /\
    (N - 2) * (N - 2) + 1 >= 2 := by
  have h1 : N - 2 >= 1 := by omega
  have h2 : (N - 2) * (N - 2) >= 1 := Int.mul_le_mul h1 h1 (by omega) (by omega)
  refine ⟨by grind, by grind, by omega⟩
