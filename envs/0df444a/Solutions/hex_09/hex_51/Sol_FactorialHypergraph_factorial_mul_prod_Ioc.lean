-- Prove2me | solution 1 for FactorialHypergraph.factorial_mul_prod_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:31:29.25213+00:00
-- url     : https://prove2.me/submissions/d3beeff3-6966-4f54-8840-c8225a6ea355

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {i j : ℕ} (h : i ≤ j) :
    i.factorial * ∏ r ∈ Finset.Ioc i j, r = j.factorial := by
  induction j with
  | zero => simp_all
  | succ n ih =>
      rcases Nat.lt_or_ge i (n + 1) with h' | h'
      · have hin : i ≤ n := Nat.lt_succ_iff.mp h'
        rw [show Finset.Ioc i (n + 1) = insert (n + 1) (Finset.Ioc i n) from
              (Finset.insert_Ioc_right_eq_Ioc_add_one hin).symm]
        rw [Finset.prod_insert (by simp)]
        rw [← mul_assoc, mul_comm (i.factorial) (n + 1), mul_assoc, ih hin,
          Nat.factorial_succ]
      · have : i = n + 1 := le_antisymm h h'
        subst this
        simp
end FactorialHypergraph
