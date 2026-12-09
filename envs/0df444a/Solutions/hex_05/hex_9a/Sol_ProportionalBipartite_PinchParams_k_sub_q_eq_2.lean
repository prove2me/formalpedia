-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.k_sub_q_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:45:09.693341+00:00
-- url     : https://prove2.me/submissions/ef55148a-d397-492d-bf71-53bcf09b8318

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.k - P.q = (P.pow2 - 1) * (P.u + P.v + 1) := by
  unfold k q
  have hp := P.pow2_ge_two
  have hmul : (P.pow2 - 1) * (P.u + P.v + 1) + (P.u + P.v + 1) = P.pow2 * (P.u + P.v + 1) := by
    calc (P.pow2 - 1) * (P.u + P.v + 1) + (P.u + P.v + 1)
        = (P.pow2 - 1) * (P.u + P.v + 1) + 1 * (P.u + P.v + 1) := by rw [Nat.one_mul]
      _ = ((P.pow2 - 1) + 1) * (P.u + P.v + 1) := by rw [← Nat.add_mul]
      _ = P.pow2 * (P.u + P.v + 1) := by rw [Nat.sub_add_cancel (by omega)]
  omega
