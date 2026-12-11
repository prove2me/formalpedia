-- Prove2me | solution 1 for FeigeMatrix.block_frobenius_beats_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:29:52.054883+00:00
-- url     : https://prove2.me/submissions/6b05911f-f750-4f29-896a-ae9633cc81dd

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (n d : Nat) (hn : 2 <= n) (hd : 2 <= d) :
    (n - 1) * (n - 1) * d < (n - 1) * (n - 1) * (d * d) := by
  have hm : 0 < (n - 1) * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hd2 : d < d * d := by
    have h1 : d * 1 < d * d := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa using h1
  exact Nat.mul_lt_mul_of_pos_left hd2 hm
