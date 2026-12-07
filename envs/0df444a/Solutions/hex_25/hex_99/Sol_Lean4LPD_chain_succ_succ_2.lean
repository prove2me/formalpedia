-- Prove2me | solution 2 for Lean4LPD.chain_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:06:26.777482+00:00
-- url     : https://prove2.me/submissions/87ba1255-7bc7-4d19-9947-620fed8de188

module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_e3.hex_d4.Def_LeanPool_LowWeightPauliDynamics_Ladder_MultiJump
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Finset
theorem solution (eps : ℕ → ℕ → ℝ) (E : ℕ → ℝ) (k m : ℕ) :
    chain eps E (k + 2) m = ∑ j ∈ Ico 1 m, eps j m * chain eps E (k + 1) (m - j) := by 
  rfl
