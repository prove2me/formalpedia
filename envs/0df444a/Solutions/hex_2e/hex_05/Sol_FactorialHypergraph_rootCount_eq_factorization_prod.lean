-- Prove2me | solution 1 for FactorialHypergraph.rootCount_eq_factorization_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:30:31.425911+00:00
-- url     : https://prove2.me/submissions/29c3b50a-acd2-4e5f-b34f-17e02b509c1f

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_f1.hex_c1.Thm_FactorialHypergraph_rootCount_one
import Theorems.hex_11.hex_da.Thm_FactorialHypergraph_rootCount_mul

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m : ℕ} (hm : m ≠ 0) :
    rootCount m = m.factorization.prod (fun p k => rootCount (p ^ k)) :=
  Nat.multiplicative_factorization rootCount rootCount_mul rootCount_one hm
end FactorialHypergraph
