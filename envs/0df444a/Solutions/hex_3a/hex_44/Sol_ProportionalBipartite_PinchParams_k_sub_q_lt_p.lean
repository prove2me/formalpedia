-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.k_sub_q_lt_p
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:44:33.688099+00:00
-- url     : https://prove2.me/submissions/6b5040b8-3635-4eea-8c91-4fcea59a3d1a

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.k - P.q < P.p := by
  unfold PinchParams.k PinchParams.q PinchParams.p
  have h2 : 2 ≤ P.pow2 := by unfold PinchParams.pow2; rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := P.r); omega
  rw [show P.pow2 * (P.u + P.v + 1) - (P.u + P.v + 1) = (P.pow2 - 1) * (P.u + P.v + 1) by rw [Nat.sub_mul, Nat.one_mul]]
  have := P.huv
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
