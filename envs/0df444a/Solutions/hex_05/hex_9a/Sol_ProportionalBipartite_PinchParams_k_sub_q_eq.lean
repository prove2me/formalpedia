-- Prove2me | solution 1 for ProportionalBipartite.PinchParams.k_sub_q_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:43:30.159044+00:00
-- url     : https://prove2.me/submissions/029b6ddd-f7a8-4573-b13d-7fb1f023a73b

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution (P : PinchParams) : P.k - P.q = (P.pow2 - 1) * (P.u + P.v + 1) := by
  unfold PinchParams.k PinchParams.q
  rw [Nat.sub_mul, Nat.one_mul]
