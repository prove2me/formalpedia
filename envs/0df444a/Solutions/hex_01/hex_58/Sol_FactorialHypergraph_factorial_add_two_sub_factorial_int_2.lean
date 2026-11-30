-- Prove2me | solution 2 for FactorialHypergraph.factorial_add_two_sub_factorial_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:54:42.34147+00:00
-- url     : https://prove2.me/submissions/278cbfb2-4004-40b5-bfdc-1ae2c158418a

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (i : ℕ) :
    ((i + 2).factorial : ℤ) - (i.factorial : ℤ) = (i.factorial : ℤ) * (i ^ 2 + 3 * i + 1) := by
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

