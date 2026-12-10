-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.delta_reg_trace_excess_on_nullity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:54:42.796937+00:00
-- url     : https://prove2.me/submissions/fbdb7ff3-7d32-49db-950c-95d72c9d7e26

import Mathlib.Tactic.Ring
import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (d r delta : Nat) (hr : r < d) (hd : 0 < delta) :
    0 < (d - r) * delta ∧ r * delta + (d - r) * delta = d * delta := by
  refine ⟨Nat.mul_pos (by omega) hd, ?_⟩
  rw [← Nat.add_mul, Nat.add_sub_cancel' hr.le]
