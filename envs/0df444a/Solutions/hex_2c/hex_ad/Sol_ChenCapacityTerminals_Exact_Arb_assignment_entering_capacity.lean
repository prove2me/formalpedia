-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.assignment_entering_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:59.882367+00:00
-- url     : https://prove2.me/submissions/e898e92f-1d8b-4eb2-8a3c-2dd53e98f5e1

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (edges : Finset E) (ends : E → V × V)
    (c s1 s2 : E → ℝ) (hs : ∀ e ∈ edges, s1 e + s2 e = c e) (q : ℝ) (U : Finset V) :
    (U.sum fun v => q - edges.sum fun e =>
        (if (ends e).1 = v then s1 e else 0) + (if (ends e).2 = v then s2 e else 0)) +
      (edges.sum fun e => (if (ends e).1 ∉ U ∧ (ends e).2 ∈ U then s2 e else 0) +
        (if (ends e).2 ∉ U ∧ (ends e).1 ∈ U then s1 e else 0)) =
    q * U.card - (edges.filter fun e => (ends e).1 ∈ U ∧ (ends e).2 ∈ U).sum c := by
  have hswap : (U.sum fun v => edges.sum fun e =>
        (if (ends e).1 = v then s1 e else 0) + (if (ends e).2 = v then s2 e else 0)) =
      edges.sum fun e => (if (ends e).1 ∈ U then s1 e else 0) + (if (ends e).2 ∈ U then s2 e else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_add_distrib]
    congr 1
    · rw [sum_ite_eq]
    · rw [sum_ite_eq]
  rw [sum_sub_distrib, hswap, sum_const, nsmul_eq_mul, sum_filter]
  have key : ∀ e ∈ edges,
      (if (ends e).1 ∉ U ∧ (ends e).2 ∈ U then s2 e else 0) +
        (if (ends e).2 ∉ U ∧ (ends e).1 ∈ U then s1 e else 0) -
      ((if (ends e).1 ∈ U then s1 e else 0) + (if (ends e).2 ∈ U then s2 e else 0)) =
      -(if (ends e).1 ∈ U ∧ (ends e).2 ∈ U then c e else 0) := by
    intro e he
    have := hs e he
    by_cases h1 : (ends e).1 ∈ U <;> by_cases h2 : (ends e).2 ∈ U <;> simp [h1, h2] <;> linarith
  have := sum_congr rfl key
  rw [sum_sub_distrib, sum_neg_distrib] at this
  rw [mul_comm]
  linarith
