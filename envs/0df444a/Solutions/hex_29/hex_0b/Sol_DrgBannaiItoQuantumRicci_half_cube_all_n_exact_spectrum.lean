-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.half_cube_all_n_exact_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:01:51.183471+00:00
-- url     : https://prove2.me/submissions/4f9c47e0-d03c-43ee-a276-326ded6412b4


theorem solution (n v : Int) (hn : n ≥ 4) (hv : v ≥ 8) :
    -- Clear factor 2 from k = n*(n-1)/2 by writing 2k = n*(n-1):
    -- 24*f(x) = 4*(x^2 - 2(n-2)*x) + 6*(n*(n-1) + 2(n-2)) - 2*n*(n-1) + 24
    let f24 (x : Int) := 4 * (x * x - 2 * (n - 2) * x) + 4 * n * (n - 1) + 12 * (n - 2) + 24
    f24 (n - 4) = 24 * n ∧
    f24 (-2) = 4 * (n * n + 6 * n - 4) ∧
    (12 * (n - 2) * v + 24) < 24 * n * v ∧
    -- Parabola margin numerator 24*(M + 1/v) = 4*n*(n-1) + 24 - 4*(n-2)^2 = 12*n + 8 > 24/v
    (4 * n * (n - 1) + 24 - 4 * (n - 2) * (n - 2)) * v > 24 := by
  dsimp only
  have hnv : 4 * 8 ≤ n * v := Int.mul_le_mul hn hv (by decide) (by omega)
  refine ⟨by grind, by grind, by grind, by grind⟩
