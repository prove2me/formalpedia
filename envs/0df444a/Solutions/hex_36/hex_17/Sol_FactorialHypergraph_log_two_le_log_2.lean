-- Prove2me | solution 2 for FactorialHypergraph.log_two_le_log
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:51:31.778157+00:00
-- url     : https://prove2.me/submissions/9c0fc61a-c6f5-4c47-9dfe-945b1dcc91b5

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem solution {n : ℕ} (hn : 2 ≤ n) : Real.log 2 ≤ Real.log n := by
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)

