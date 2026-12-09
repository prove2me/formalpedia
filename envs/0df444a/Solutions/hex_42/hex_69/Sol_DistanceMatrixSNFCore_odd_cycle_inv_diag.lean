-- Prove2me | solution 1 for DistanceMatrixSNFCore.odd_cycle_inv_diag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:48:44.455093+00:00
-- url     : https://prove2.me/submissions/a7139be3-ca11-40ef-b87a-42516a3ad352

theorem solution (r : Nat) (hr : r ≥ 1) :
    (4 * r - 2) + 4 = 2 * (2 * r + 1) := by
  omega
