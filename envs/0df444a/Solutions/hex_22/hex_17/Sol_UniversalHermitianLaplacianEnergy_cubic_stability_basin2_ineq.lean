-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.cubic_stability_basin2_ineq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:51:26.383639+00:00
-- url     : https://prove2.me/submissions/059a14ae-9ca7-4918-90da-e8bcbb3d5ad5

import Theorems.hex_39.hex_d0.Thm_UniversalHermitianLaplacianEnergy_cubic_stability_basin2_identity
import Theorems.hex_42.hex_66.Thm_UniversalHermitianLaplacianEnergy_sq_nonneg

open UniversalHermitianLaplacianEnergy

theorem solution (n k : Int) (hn : 0 <= n) (hk : n <= 2 * k) :
    5 * n * ((3 * k - 2 * n) * (3 * k - 2 * n)) <=
      2 * (4 * (n * (n * n)) - 27 * (k * k * (n - k))) ∧
    27 * (k * k * (n - k)) <= 4 * (n * (n * n)) := by
  have hid := cubic_stability_basin2_identity n k
  have hsq : 0 <= (3 * k - 2 * n) * (3 * k - 2 * n) := sq_nonneg (3 * k - 2 * n)
  have hlin : 5 * n <= 2 * (3 * k + n) := by omega
  have hmul : 5 * n * ((3 * k - 2 * n) * (3 * k - 2 * n)) <=
      2 * (3 * k + n) * ((3 * k - 2 * n) * (3 * k - 2 * n)) :=
    Int.mul_le_mul_of_nonneg_right hlin hsq
  have hcomm : 2 * (3 * k + n) * ((3 * k - 2 * n) * (3 * k - 2 * n)) =
      2 * (((3 * k - 2 * n) * (3 * k - 2 * n)) * (3 * k + n)) := by
    rw [Int.mul_assoc 2 (3 * k + n) _, Int.mul_comm (3 * k + n) _]
  have hnonneg : 0 <= ((3 * k - 2 * n) * (3 * k - 2 * n)) * (3 * k + n) :=
    Int.mul_nonneg hsq (by omega)
  exact ⟨by omega, by omega⟩
