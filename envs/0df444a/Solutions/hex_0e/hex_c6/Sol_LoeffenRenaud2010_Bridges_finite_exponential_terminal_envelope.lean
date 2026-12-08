-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_exponential_terminal_envelope
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:12:37.991616+00:00
-- url     : https://prove2.me/submissions/bdae469a-1073-4076-b237-aa58ced7ec35

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false

theorem solution (N : ℕ) (c : ℕ → ℝ) (q t r B : ℝ)
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hr : r ≤ B) :
    ‖Real.exp (-q*t) * (∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*r))‖ ≤
      ∑ i ∈ Finset.range N, |c i| * Real.exp ((i:ℝ)*B) := by
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  have h1 : Real.exp (-q*t) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg hq ht; linarith)
  calc Real.exp (-q*t) * |∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*r)|
        ≤ 1 * |∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*r)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |∑ i ∈ Finset.range N, c i*Real.exp ((i:ℝ)*r)| := one_mul _
    _ ≤ ∑ i ∈ Finset.range N, |c i*Real.exp ((i:ℝ)*r)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, Real.abs_exp]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg i))) (abs_nonneg _)

