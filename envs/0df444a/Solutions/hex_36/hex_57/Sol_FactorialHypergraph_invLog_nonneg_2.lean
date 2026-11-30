-- Prove2me | solution 2 for FactorialHypergraph.invLog_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:49:16.669599+00:00
-- url     : https://prove2.me/submissions/23550e1d-266e-4ce2-8bc7-13ab4e542926

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem solution {n : ℕ} (_hn : 2 ≤ n) : 0 ≤ invLog n := by
  unfold invLog
  have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have := Real.log_nonneg this
  positivity

