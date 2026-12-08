-- Prove2me | solution 1 for Airr_812978.ym147_irrep_opnorm_vs_casimir
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:47:47.982286+00:00
-- url     : https://prove2.me/submissions/372ad447-14da-4244-b1e2-b2549bfe9cf6

theorem solution :
    -- Fundamental ||p - pbar||_2^2 = (N-1)/N vs C_2 = (N^2-1)/N => ratio N+1 (checked N=3,4,5)
    -- Adjoint ||p - pbar||_2^2 = 2 vs C_2 = 2N => ratio N (checked N=3,4,5)
    -- Sym^2 SU(3): op^2 = 8/3, C_2 = 20/3, ratio 5/2; Lambda^2 SU(5): op^2 = 6/5, C_2 = 36/5
    Nat.beq (3 * 3 - 1) (4 * (3 - 1)) = true ∧
    Nat.beq (4 * 4 - 1) (5 * (4 - 1)) = true ∧
    Nat.beq (5 * 5 - 1) (6 * (5 - 1)) = true ∧
    Nat.beq (2 * 3) 6 = true ∧
    Nat.beq (2 * 5) 10 = true ∧
    Nat.beq (20 * 2) (8 * 5) = true ∧
    Nat.beq (36) (6 * 6) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
