-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.heavy_path_excluded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:24:20.271958+00:00
-- url     : https://prove2.me/submissions/6371ba70-4c08-4a14-afa5-18d6560b6249

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

theorem heavy_path_cross {V : Type} (R : V → V → Prop) (X : Set V) (a b : V)
    (hab : Relation.ReflTransGen R a b) (ha : a ∉ X) (hb : b ∈ X) :
    ∃ x y, R x y ∧ x ∉ X ∧ y ∈ X := by
  induction hab with
  | refl => exact absurd hb ha
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ X
    · exact ih hc
    · exact ⟨c, d, hcd, hc, hb⟩

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (r : V) (H : ℝ) (X : Finset V) (hr : r ∉ X) (v : V) (hv : v ∈ X)
    -- v is reached from r by a path of H-arcs (arcs of capacity at least H)
    (hpath : Relation.ReflTransGen (fun x y => ∃ e ∈ arcs, tl e = x ∧ hd e = y ∧ H ≤ c e) r v) :
    -- then X pays at least H
    H ≤ arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0 := by
  obtain ⟨x, y, ⟨e, he, hx, hy, hH⟩, hxX, hyX⟩ :=
    heavy_path_cross _ (X : Set V) r v hpath (by simpa using hr) (by simpa using hv)
  have hterm : (if tl e ∉ X ∧ hd e ∈ X then c e else 0) = c e := by
    rw [if_pos]; rw [hx, hy]; exact ⟨by simpa using hxX, by simpa using hyX⟩
  calc H ≤ c e := hH
    _ = (if tl e ∉ X ∧ hd e ∈ X then c e else 0) := hterm.symm
    _ ≤ arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0 :=
        single_le_sum (f := fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0)
          (fun e he => by split_ifs <;> [exact hc e he; exact le_refl 0]) he
