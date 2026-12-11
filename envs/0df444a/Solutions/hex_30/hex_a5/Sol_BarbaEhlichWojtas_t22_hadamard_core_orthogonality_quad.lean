-- Prove2me | solution 1 for BarbaEhlichWojtas.t22_hadamard_core_orthogonality_quad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:52:57.07979+00:00
-- url     : https://prove2.me/submissions/409dd297-6837-4308-a8b6-e986f8f3669b

import Mathlib

theorem solution (r : Int) :
    let s := r * r
    let N := 4 * s - 1;
    -(N * N) - 2 * N * (1 - 2 * r) + N * (1 - 2 * r) * (1 - 2 * r) = 0 := by
  intro s N
  simp only [s, N]
  ring
