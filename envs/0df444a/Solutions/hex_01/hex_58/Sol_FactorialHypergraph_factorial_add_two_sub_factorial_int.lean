-- Prove2me | solution 1 for FactorialHypergraph.factorial_add_two_sub_factorial_int
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:54:50.34615+00:00
-- url     : https://prove2.me/submissions/2eb15d31-d1d7-4bee-af0d-b22cafb88997

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (i : ℕ) :
    ((i + 2).factorial : ℤ) - (i.factorial : ℤ) = (i.factorial : ℤ) * (i ^ 2 + 3 * i + 1) := by
  have h : ((i + 2).factorial : ℤ) = (i.factorial : ℤ) * (i ^ 2 + 3 * i + 2) := by
    push_cast [Nat.factorial_succ]
    ring
  rw [h]; ring
end FactorialHypergraph
