-- Prove2me | solution 1 for FactorialHypergraph.log_factorial_succ_ge
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T17:40:34.543631+00:00
-- url     : https://prove2.me/submissions/43b2e346-94bf-4133-be3b-fd2e53d8422d

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) * Real.log L - 2 * L ≤ Real.log (((L + 1).factorial : ℝ)) := by
  have hn' : (0:ℝ) < L := by exact_mod_cast hL
  have hf : (0:ℝ) < (L.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos L
  have h := Real.pow_div_factorial_le_exp _ hn'.le L
  rw [div_le_iff₀ hf] at h
  have h2 : Real.log ((L:ℝ) ^ L) ≤ Real.log (Real.exp L * L.factorial) :=
    Real.log_le_log (pow_pos hn' L) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h2
  have h3 : Real.log (L.factorial : ℝ) ≤ Real.log (((L + 1).factorial : ℝ)) := by
    apply Real.log_le_log hf
    exact_mod_cast Nat.factorial_le (Nat.le_succ L)
  linarith
