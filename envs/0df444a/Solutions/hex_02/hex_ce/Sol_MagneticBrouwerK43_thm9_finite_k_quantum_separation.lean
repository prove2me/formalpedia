-- Prove2me | solution 1 for MagneticBrouwerK43.thm9_finite_k_quantum_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:21:36.827764+00:00
-- url     : https://prove2.me/submissions/cc6b3938-7e05-4117-8e13-1867ad5264f3

theorem solution :
    (4 < 5) ∧
    (48 < 64) ∧
    (36 < 45) ∧
    (25 < 26) ∧
    (21 < 24) ∧
    (231 < 252) ∧
    ((3 * 16 - 2 * 8 + 2 * 4 - 2) / 2 = 19) ∧
    ((3 * 3 * 2 * 7) / 2 = 63) ∧
    ((3 * 5 * 4 * 21) / 2 = 630) ∧
    ((2 : Nat) ^ 7 < 8 ^ 3) := by
  decide
