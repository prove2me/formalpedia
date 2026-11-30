-- Prove2me | solution 1 for FactorialHypergraph.sum_log_eq_log_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:53:12.263642+00:00
-- url     : https://prove2.me/submissions/799b04f1-6775-43f7-aa4d-f207da445779

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log n = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ]
    have h1 : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring
end FactorialHypergraph
