-- Prove2me | solution 2 for NevoPeevaHallEngine.complement_adj_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:56:25.085057+00:00
-- url     : https://prove2.me/submissions/8cb1e703-1f7c-43d9-aa66-ecaea3b09ad1

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : u ≠ v) :
    (complement G).adj u v = !(G.adj u v) := by
  show cond (u == v) false (!(G.adj u v)) = !(G.adj u v)
  rw [beq_false_of_ne h]
  rfl
