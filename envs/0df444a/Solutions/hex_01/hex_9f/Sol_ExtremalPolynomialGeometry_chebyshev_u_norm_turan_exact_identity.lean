-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebyshev_u_norm_turan_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:40:52.271529+00:00
-- url     : https://prove2.me/submissions/68b8c38d-1d86-4619-9271-8ada0e8e0992

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_3d.hex_f2.Thm_ExtremalPolynomialGeometry_int_sq_eq_zero_iff
import Theorems.hex_aa.hex_ac.Thm_ExtremalPolynomialGeometry_sq_nonneg

open ExtremalPolynomialGeometry

theorem solution
    (n Un Unm Unp : Int) (htur : Un ^ 2 - Unm * Unp = 1) (hbnd : Un ^ 2 ≤ (n + 1) ^ 2) :
    n * (n + 2) * Un ^ 2 - (n + 1) ^ 2 * (Unm * Unp) = (n + 1) ^ 2 - Un ^ 2 ∧
    0 ≤ (n + 1) ^ 2 - Un ^ 2 ∧
    (n + 1) ^ 2 - Un ^ 2 ≤ (n + 1) ^ 2 ∧
    ((n + 1) ^ 2 - Un ^ 2 = (n + 1) ^ 2 ↔ Un = 0) := by
  have h1 : Unm * Unp = Un ^ 2 - 1 := by omega
  have hid : n * (n + 2) * Un ^ 2 - (n + 1) ^ 2 * (Unm * Unp) = (n + 1) ^ 2 - Un ^ 2 := by
    rw [h1]; grind
  have hsq := sq_nonneg Un
  have hiff : (n + 1) ^ 2 - Un ^ 2 = (n + 1) ^ 2 ↔ Un = 0 := by
    constructor
    · intro h; exact (int_sq_eq_zero_iff Un).mp (by omega)
    · intro h; rw [h]; grind
  exact ⟨hid, by omega, by omega, hiff⟩
