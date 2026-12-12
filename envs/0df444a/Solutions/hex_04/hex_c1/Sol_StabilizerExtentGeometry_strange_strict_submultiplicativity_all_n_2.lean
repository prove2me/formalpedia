-- Prove2me | solution 2 for StabilizerExtentGeometry.strange_strict_submultiplicativity_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:09:45.544356+00:00
-- url     : https://prove2.me/submissions/573c7426-ec0c-4031-b58c-33979d5c390f

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution :
    ∀ n : Nat, 2 ≤ n → 3 ^ (n / 2) * 2 ^ (n % 2) < 2 ^ n := by
  intro n hn
  match n with
  | 0 | 1 => omega
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    have ih := solution (k + 2) (by omega)
    have hdiv : (k + 4) / 2 = (k + 2) / 2 + 1 := by omega
    have hmod : (k + 4) % 2 = (k + 2) % 2 := by omega
    rw [hdiv, hmod, Nat.pow_succ]
    have h4 : 2 ^ (k + 4) = 4 * 2 ^ (k + 2) := by
      have : k + 4 = (k + 2) + 2 := by omega
      rw [this, Nat.pow_add]; omega
    rw [h4]
    have hre : 3 ^ ((k + 2) / 2) * 3 * 2 ^ ((k + 2) % 2) = 3 * (3 ^ ((k + 2) / 2) * 2 ^ ((k + 2) % 2)) := by ac_rfl
    rw [hre]
    omega
