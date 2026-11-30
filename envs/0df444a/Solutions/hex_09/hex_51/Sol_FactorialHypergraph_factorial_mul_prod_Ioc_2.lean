-- Prove2me | solution 2 for FactorialHypergraph.factorial_mul_prod_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:53:09.130137+00:00
-- url     : https://prove2.me/submissions/833fcc66-c626-4438-97c6-da95936a2d1e

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {i j : ℕ} (h : i ≤ j) :
    i.factorial * ∏ r ∈ Finset.Ioc i j, r = j.factorial := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Finset.prod_Ioc_succ_top (by omega), ← mul_assoc, ih, Nat.factorial_succ]
    ring

