-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.delta_reg_trace_excess_on_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:00:26.82248+00:00
-- url     : https://prove2.me/submissions/963f397c-31a7-4aaa-9b8a-217469c88154

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (d r delta : Nat) (hr : r < d) (hd : 0 < delta) :
    0 < (d - r) * delta ∧ r * delta + (d - r) * delta = d * delta := by
  constructor
  · exact Nat.mul_pos (by omega) hd
  · rw [← Nat.add_mul]
    have hsum : r + (d - r) = d := by omega
    rw [hsum]
