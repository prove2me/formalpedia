-- Prove2me | solution 1 for MMSAuditStability.int_pow_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:25:45.980978+00:00
-- url     : https://prove2.me/submissions/26b0afe1-a36d-4d8a-ab5d-647fa2b96532

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (z : Int) (hz : 0 < z) (n : Nat) : 0 < z ^ n := by
  induction n with
  | zero => rw [Int.pow_zero]; omega
  | succ m ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih hz
