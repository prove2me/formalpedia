-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm32_saturation_manifold_dimension
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:43:34.125405+00:00
-- url     : https://prove2.me/submissions/dd740ae2-0e8e-4fa8-ae53-4fdd76f5988c

theorem solution (N : Int) (hN : N >= 3) :
    (N - 1) * (N - 1) - 1 = N * N - 2 * N /\
    N * N - 2 * N >= 3 /\
    (N * N - 1) - (N * N - 2 * N) = 2 * N - 1 := by
  have h1 : N - 2 >= 1 := by omega
  have h2 : N * (N - 2) >= 3 := Int.mul_le_mul hN h1 (by omega) (by omega)
  have h3 : N * N - 2 * N = N * (N - 2) := by grind
  refine ⟨by grind, by omega, by grind⟩
