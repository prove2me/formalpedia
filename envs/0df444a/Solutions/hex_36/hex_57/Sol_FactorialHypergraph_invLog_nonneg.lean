-- Prove2me | solution 1 for FactorialHypergraph.invLog_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:14:26.120346+00:00
-- url     : https://prove2.me/submissions/4707ac19-a487-456f-aa56-b6997851bfd8

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {n : ℕ} (_hn : 2 ≤ n) : 0 ≤ invLog n := by
  rw [invLog]
  positivity
end FactorialHypergraph
