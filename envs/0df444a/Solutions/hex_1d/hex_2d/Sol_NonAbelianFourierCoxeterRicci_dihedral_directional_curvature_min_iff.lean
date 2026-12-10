-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.dihedral_directional_curvature_min_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:57:21.541325+00:00
-- url     : https://prove2.me/submissions/84118396-3fe9-40e1-9b25-a322510f4337

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution (m k : Int) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    m ≤ m + 2 * (k - 1) * (m - k) ∧
    (m + 2 * (k - 1) * (m - k) = m ↔ k = 1 ∨ k = m) := by
  have hnn : 0 ≤ (k - 1) * (m - k) := Int.mul_nonneg (by omega) (by omega)
  have hassoc : 2 * (k - 1) * (m - k) = 2 * ((k - 1) * (m - k)) := by grind
  rw [hassoc]
  constructor
  · omega
  · constructor
    · intro heq
      have hprod : (k - 1) * (m - k) = 0 := by omega
      cases Int.mul_eq_zero.mp hprod with
      | inl h1 => left; omega
      | inr h2 => right; omega
    · rintro (rfl | rfl) <;> grind
