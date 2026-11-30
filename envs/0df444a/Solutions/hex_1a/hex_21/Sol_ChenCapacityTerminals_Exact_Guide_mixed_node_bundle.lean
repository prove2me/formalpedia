-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.mixed_node_bundle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:25:39.646299+00:00
-- url     : https://prove2.me/submissions/958ecf67-83d6-4118-865c-49217ca188a4

import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

theorem mixed_path_crossing {α : Type} (R : α → α → Prop) (col : α → Bool) (a b : α)
    (hab : Relation.ReflTransGen R a b) (ha : col a = false) (hb : col b = true) :
    ∃ x y, R x y ∧ col x = false ∧ col y = true := by
  induction hab with
  | refl => rw [ha] at hb; exact absurd hb (by decide)
  | tail hac hcb ih =>
    rename_i c d
    by_cases hc : col c = true
    · exact ih hc
    · exact ⟨c, d, hcb, by simpa using hc, hb⟩

theorem solution {V : Type} (S : Set (Finset V)) (X : Finset V) (w : V → Finset V → ℝ) (τ : ℝ)
    -- the quotient digraph on the children of a merge node is strongly connected, where
    -- A → C means one original vertex u ∈ A sends more than τ into C
    (hscc : ∀ A ∈ S, ∀ B ∈ S, Relation.ReflTransGen
      (fun A C => A ∈ S ∧ C ∈ S ∧ ∃ u ∈ A, τ < w u C) A B)
    -- the children are monochromatic: wholly inside X or disjoint from X
    (hmono : ∀ A ∈ S, A ⊆ X ∨ Disjoint A X)
    -- the node is mixed: it has a nonempty inside child and a nonempty outside child
    (hin : ∃ B ∈ S, B ⊆ X) (hout : ∃ A ∈ S, A.Nonempty ∧ Disjoint A X) :
    -- then a single original tail u outside X, in an outside child, sends more than τ
    -- into an inside child: a bundle of weight > τ internal to the node that enters X
    ∃ A ∈ S, ∃ B ∈ S, B ⊆ X ∧ ∃ u ∈ A, u ∉ X ∧ τ < w u B := by
  classical
  obtain ⟨B, hBS, hBX⟩ := hin
  obtain ⟨A, hAS, hAne, hAX⟩ := hout
  have hAcol : decide (A ⊆ X) = false := by
    rw [decide_eq_false_iff_not]
    intro hsub
    obtain ⟨a, ha⟩ := hAne
    exact Finset.disjoint_left.mp hAX ha (hsub ha)
  obtain ⟨x, y, ⟨hx, hy, u, hu, hw⟩, hcx, hcy⟩ :=
    mixed_path_crossing _ (fun A => decide (A ⊆ X)) A B (hscc A hAS B hBS) hAcol
      (by simpa using hBX)
  have hxX : Disjoint x X := by
    rcases hmono x hx with h | h
    · simp [h] at hcx
    · exact h
  exact ⟨x, hx, y, hy, by simpa using hcy, u, hu, Finset.disjoint_left.mp hxX hu, hw⟩
