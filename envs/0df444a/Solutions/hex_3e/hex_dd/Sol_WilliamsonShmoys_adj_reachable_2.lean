-- Prove2me | solution 2 for WilliamsonShmoys.adj_reachable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:57.91048+00:00
-- url     : https://prove2.me/submissions/926bdbcb-9fd8-4823-acc6-c1b1ebc445a8

import Mathlib

set_option autoImplicit false
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V}
    (h : G.Adj u v) : G.Reachable u v := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
