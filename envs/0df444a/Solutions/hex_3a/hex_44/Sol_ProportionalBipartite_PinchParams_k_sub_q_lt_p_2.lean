-- Prove2me | solution 2 for ProportionalBipartite.PinchParams.k_sub_q_lt_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:45:43.351885+00:00
-- url     : https://prove2.me/submissions/c12d2e75-8e1b-4929-832f-68c38abbf02e

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_05.hex_9a.Thm_ProportionalBipartite_PinchParams_k_sub_q_eq
import Theorems.hex_78.hex_fa.Thm_ProportionalBipartite_PinchParams_pow2_ge_two

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.k - P.q < P.p := by
  rw [P.k_sub_q_eq]
  unfold p
  have hp := P.pow2_ge_two
  have h1 : P.u + P.v + 1 < 2 * P.v + 1 := by have := P.huv; omega
  exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
