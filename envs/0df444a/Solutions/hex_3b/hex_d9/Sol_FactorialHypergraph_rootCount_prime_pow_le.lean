-- Prove2me | solution 1 for FactorialHypergraph.rootCount_prime_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:47:02.054107+00:00
-- url     : https://prove2.me/submissions/63855950-c279-4722-8edd-3edf2e79ed85

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_08.hex_2a.Thm_FactorialHypergraph_card_le_rootCount


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p e : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (he : 1 ≤ e) :
    rootCount (p ^ e) ≤ rootCount p := by
  classical
  refine card_le_rootCount hp hp5 he _ ?_ ?_
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    exact Nat.ModEq.eq_of_lt_of_lt hij hi.1 hj.1
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
end FactorialHypergraph
