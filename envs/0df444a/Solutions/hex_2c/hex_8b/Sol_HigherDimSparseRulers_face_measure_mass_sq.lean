-- Prove2me | solution 1 for HigherDimSparseRulers.face_measure_mass_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:39:47.393821+00:00
-- url     : https://prove2.me/submissions/ffc0b4b0-c01e-4e7d-ae40-748d7c9617b0

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (d : Nat) (hd : 1 ≤ d) :
    (2 ^ (d - 1) + 2 ^ (d - 1)) ^ 2 = 2 * 2 ^ d * 2 ^ (d - 1) := by
  cases d with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h2 : 2 ^ k + 2 ^ k = 2 * 2 ^ k := by omega
    rw [h2, ← Nat.mul_assoc (2 * 2 ^ k) 2 (2 ^ k), Nat.mul_assoc 2 (2 ^ k) 2]
