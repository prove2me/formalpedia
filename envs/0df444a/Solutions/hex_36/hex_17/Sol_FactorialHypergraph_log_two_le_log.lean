-- Prove2me | solution 1 for FactorialHypergraph.log_two_le_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:14:25.393832+00:00
-- url     : https://prove2.me/submissions/d0b12a4a-18b5-4920-9440-47654d7605a5

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hn)
end FactorialHypergraph
