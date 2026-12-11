-- Prove2me | solution 1 for QuantumAllostery.T30_allN_fully_bound_universal_witness
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:15:40.479026+00:00
-- url     : https://prove2.me/submissions/9c47e675-34ac-4396-a68f-2712c2f4fc0d


theorem solution (K N : Int) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    -- With b = 1/(4*N^2 + 1), N^2 * b < 1/4 <= K/4:
    4 * (N * N) < K * (4 * (N * N) + 1) := by
  have h0 : 0 ≤ N * N := Int.mul_nonneg (by omega) (by omega)
  have h := Int.mul_le_mul_of_nonneg_right hK (show (0:Int) ≤ 4 * (N * N) + 1 by omega)
  grind
