-- Prove2me | solution 1 for StabilizerExtentGeometry.dual_prime_ge5_classical_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:03:41.601903+00:00
-- url     : https://prove2.me/submissions/14137006-3b44-4805-80ae-e3da148a5152

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_28.hex_3c.Thm_StabilizerExtentGeometry_mul_sq_expand

open StabilizerExtentGeometry

theorem solution :
    ∀ d m : Nat, 5 ≤ d → 1 ≤ m → m * m ≤ d ^ (m - 1) := by
  intro d m hd hm
  match m with
  | 0 => contradiction
  | 1 => simp
  | 2 => simp; omega
  | k + 3 =>
    have ih : (k + 2) * (k + 2) ≤ d ^ (k + 1) :=
      solution d (k + 2) hd (by omega)
    have hstep : (k + 3) * (k + 3) ≤ 5 * ((k + 2) * (k + 2)) := by
      rw [mul_sq_expand k 3, mul_sq_expand k 2]
      omega
    have hmul : 5 * ((k + 2) * (k + 2)) ≤ d * d ^ (k + 1) :=
      Nat.mul_le_mul hd ih
    have hpow : d ^ (k + 3 - 1) = d * d ^ (k + 1) := by
      have hs : k + 3 - 1 = (k + 1) + 1 := by omega
      rw [hs, Nat.pow_succ, Nat.mul_comm]
    omega
