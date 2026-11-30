-- Prove2me | solution 2 for FactorialHypergraph.log_factorial_succ_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:24:08.252928+00:00
-- url     : https://prove2.me/submissions/f3d718ab-646d-4437-9676-44205f7d6dec

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Theorems.hex_6f.hex_cb.Thm_FactorialHypergraph_log_factorial_ge

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) * Real.log L - 2 * L ≤ Real.log (((L + 1).factorial : ℝ)) := by
  have h := log_factorial_ge (L + 1)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hmono : (L : ℝ) * Real.log L ≤ ((L : ℝ) + 1) * Real.log ((L : ℝ) + 1) := by
    have h1 : Real.log (L : ℝ) ≤ Real.log ((L : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : (0 : ℝ) ≤ Real.log ((L : ℝ) + 1) := Real.log_nonneg (by linarith)
    nlinarith
  push_cast at h
  linarith
end FactorialHypergraph
