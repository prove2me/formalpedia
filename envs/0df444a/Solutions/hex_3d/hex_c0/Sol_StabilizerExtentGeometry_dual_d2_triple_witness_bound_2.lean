-- Prove2me | solution 2 for StabilizerExtentGeometry.dual_d2_triple_witness_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:02:39.501548+00:00
-- url     : https://prove2.me/submissions/2af4bb74-003e-4d5d-a057-7e53d2fec801

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_28.hex_3c.Thm_StabilizerExtentGeometry_mul_sq_expand

open StabilizerExtentGeometry

theorem solution :
    ∀ m : Nat, 1 ≤ m → 4 * (m * m) ≤ 9 * 2 ^ (m - 1) := by
  intro m hm
  match m with
  | 0 => contradiction
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 =>
    have ih : 4 * ((k + 4) * (k + 4)) ≤ 9 * 2 ^ (k + 3) :=
      solution (k + 4) (by omega)
    have hstep : 4 * ((k + 5) * (k + 5)) ≤ 2 * (4 * ((k + 4) * (k + 4))) := by
      rw [mul_sq_expand k 5, mul_sq_expand k 4]
      omega
    have hpow : 9 * 2 ^ (k + 5 - 1) = 2 * (9 * 2 ^ (k + 3)) := by
      have hs : k + 5 - 1 = (k + 3) + 1 := by omega
      rw [hs, Nat.pow_succ]; omega
    omega
