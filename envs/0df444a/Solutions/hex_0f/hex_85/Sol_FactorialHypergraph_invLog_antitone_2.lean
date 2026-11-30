-- Prove2me | solution 2 for FactorialHypergraph.invLog_antitone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:51:36.092596+00:00
-- url     : https://prove2.me/submissions/9da8d14b-6c54-48ce-86fd-51ea81781e8e

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem solution {n : ℕ} (hn : 2 ≤ n) : invLog (n + 1) ≤ invLog n := by
  unfold invLog
  have h2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hle : Real.log (n:ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by push_cast; linarith)
  exact one_div_le_one_div_of_le hpos hle

