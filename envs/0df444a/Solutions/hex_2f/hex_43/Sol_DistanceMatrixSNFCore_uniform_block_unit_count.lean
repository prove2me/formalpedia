-- Prove2me | solution 1 for DistanceMatrixSNFCore.uniform_block_unit_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:46:41.71089+00:00
-- url     : https://prove2.me/submissions/0a1cf231-8278-40de-a768-b6d01ceb8411

theorem solution (b q : Nat) (hq : q ≥ 2) :
    (1 + b * (q - 1)) - b + 1 = b * (q - 2) + 2 := by
  have h1 : b * (q - 1) = b * (q - 2) + b := by
    have hq2 : q - 1 = (q - 2) + 1 := by omega
    rw [hq2, Nat.mul_add, Nat.mul_one]
  omega
