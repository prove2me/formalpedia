-- Prove2me | solution 1 for FactorialHypergraph.invLog_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:14:45.739703+00:00
-- url     : https://prove2.me/submissions/2935627c-b447-4a69-af73-9e48919abc02

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_8c.hex_36.Thm_FactorialHypergraph_log_pos_of_two_le

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) : invLog (n + 1) ≤ invLog n := by
  have h1 : 0 < Real.log n := log_pos_of_two_le hn
  have h2 : Real.log n ≤ Real.log (n + 1 : ℕ) := by
    apply Real.log_le_log (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hn)
    exact_mod_cast Nat.le_succ n
  rw [invLog, invLog]
  exact one_div_le_one_div_of_le h1 h2
end FactorialHypergraph
