-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.indegree_mass_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:23:09.090411+00:00
-- url     : https://prove2.me/submissions/7859ec92-5d43-429b-a4be-3af9fe243f1b

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (Vs : Finset V) (r : V) (arcs : Finset E) (hd : E → V) :
    -- b(r) = 1 and b(v) = 1 + deg⁻(v) at the nonroots: then b(V) ≤ n + m = M ...
    (Vs.sum fun v => if v = r then 1 else 1 + (arcs.filter fun e => hd e = v).card) ≤
      Vs.card + arcs.card ∧
    -- ... with equality once the arcs entering r are discarded (all heads lie in V \ {r})
    ((∀ e ∈ arcs, hd e ∈ Vs ∧ hd e ≠ r) →
      (Vs.sum fun v => if v = r then 1 else 1 + (arcs.filter fun e => hd e = v).card) =
        Vs.card + arcs.card) := by
  have hsplit : (Vs.sum fun v => if v = r then 1 else 1 + (arcs.filter fun e => hd e = v).card) =
      Vs.card + (arcs.filter fun e => hd e ∈ Vs.filter fun v => v ≠ r).card := by
    have : ∀ v ∈ Vs, (if v = r then 1 else 1 + (arcs.filter fun e => hd e = v).card) =
        1 + (if v ≠ r then (arcs.filter fun e => hd e = v).card else 0) := by
      intro v _
      by_cases h : v = r <;> simp [h]
    rw [sum_congr rfl this, sum_add_distrib, ← sum_filter, sum_card_fiberwise_eq_card_filter]
    simp
  constructor
  · rw [hsplit]
    have := card_filter_le arcs (fun e => hd e ∈ Vs.filter fun v => v ≠ r)
    omega
  · intro hall
    rw [hsplit, filter_true_of_mem]
    intro e he
    rw [mem_filter]
    exact ⟨(hall e he).1, (hall e he).2⟩
