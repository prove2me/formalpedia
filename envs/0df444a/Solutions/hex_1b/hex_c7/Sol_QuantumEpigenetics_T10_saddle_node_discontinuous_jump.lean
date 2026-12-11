-- Prove2me | solution 1 for QuantumEpigenetics.T10_saddle_node_discontinuous_jump
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:01:20.449921+00:00
-- url     : https://prove2.me/submissions/624243b8-c64a-4b21-9a0a-edb5990dc6e5

theorem solution (d : Int) (hd : 3 ≤ d) :
    0 < d - 2 := by
  omega
