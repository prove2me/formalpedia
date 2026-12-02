-- Prove2me | solution 1 for OneOfManyCC.walk_protocol
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:39:14.969163+00:00
-- url     : https://prove2.me/submissions/197448b4-8dae-4c98-828f-b6bc52c5b2f8

import Mathlib
import Definitions.hex_ab.hex_2b.Def_OneOfManyCC_CC
import Definitions.hex_35.hex_f0.Def_OneOfManyCC_OneOut
import Definitions.hex_6b.hex_cf.Def_OneOfManyCC_Formula
import Definitions.hex_cb.hex_4a.Def_OneOfManyCC_rectFn

section
namespace OneOfManyCC
namespace Dev.Walk

theorem walk_aux {A B O : Type} [Fintype O] (R : A → B → O → Prop) (k : ℕ) (D : ℕ)
    (hD : ∀ r : SolvableRect k R, ∃ P : Protocol A B O, P.depth ≤ D ∧ P.SolvesOn R r.1.1 r.1.2) :
    ∀ (φ : Formula (SolvableRect k R)) (A' : Set A) (B' : Set B),
      (∀ x ∈ A', φ.eval rectFn (Sum.inl x) = false) →
      (∀ y ∈ B', φ.eval rectFn (Sum.inr y) = true) →
      ∃ P : Protocol A B O, P.SolvesOn R A' B' ∧ P.depth ≤ φ.depth + D := by
  intro φ
  induction φ with
  | leaf r =>
    intro A' B' hz ho
    obtain ⟨P, hd, hs⟩ := hD r
    refine ⟨P, ?_, by simpa [Formula.depth] using hd⟩
    intro x hx y hy
    apply hs
    · have := hz x hx
      simp [Formula.eval, rectFn] at this
      exact this
    · have := ho y hy
      simp [Formula.eval, rectFn] at this
      exact this
  | and φ ψ ihφ ihψ =>
    intro A' B' hz ho
    classical
    obtain ⟨P₁, hs₁, hd₁⟩ := ihφ {x | x ∈ A' ∧ φ.eval rectFn (Sum.inl x) = false} B'
      (fun x hx => hx.2) (fun y hy => by
        have := ho y hy
        simp only [Formula.eval, Bool.and_eq_true] at this
        exact this.1)
    obtain ⟨P₀, hs₀, hd₀⟩ := ihψ {x | x ∈ A' ∧ φ.eval rectFn (Sum.inl x) ≠ false} B'
      (fun x hx => by
        have := hz x hx.1
        simp only [Formula.eval, Bool.and_eq_false_iff] at this
        rcases this with h | h
        · exact absurd h hx.2
        · exact h)
      (fun y hy => by
        have := ho y hy
        simp only [Formula.eval, Bool.and_eq_true] at this
        exact this.2)
    refine ⟨Protocol.alice (fun x => decide (φ.eval rectFn (Sum.inl x) = false)) P₀ P₁, ?_, ?_⟩
    · intro x hx y hy
      by_cases h : φ.eval rectFn (Sum.inl x) = false
      · simp only [Protocol.eval, h, decide_true, if_true]
        exact hs₁ x ⟨hx, h⟩ y hy
      · simp only [Protocol.eval, h, decide_false, Bool.false_eq_true, if_false]
        exact hs₀ x ⟨hx, h⟩ y hy
    · simp only [Protocol.depth, Formula.depth]
      omega
  | or φ ψ ihφ ihψ =>
    intro A' B' hz ho
    classical
    obtain ⟨P₁, hs₁, hd₁⟩ := ihφ A' {y | y ∈ B' ∧ φ.eval rectFn (Sum.inr y) = true}
      (fun x hx => by
        have := hz x hx
        simp only [Formula.eval, Bool.or_eq_false_iff] at this
        exact this.1) (fun y hy => hy.2)
    obtain ⟨P₀, hs₀, hd₀⟩ := ihψ A' {y | y ∈ B' ∧ φ.eval rectFn (Sum.inr y) ≠ true}
      (fun x hx => by
        have := hz x hx
        simp only [Formula.eval, Bool.or_eq_false_iff] at this
        exact this.2)
      (fun y hy => by
        have := ho y hy.1
        simp only [Formula.eval, Bool.or_eq_true] at this
        rcases this with h | h
        · exact absurd h hy.2
        · exact h)
    refine ⟨Protocol.bob (fun y => decide (φ.eval rectFn (Sum.inr y) = true)) P₀ P₁, ?_, ?_⟩
    · intro x hx y hy
      by_cases h : φ.eval rectFn (Sum.inr y) = true
      · simp only [Protocol.eval, h, decide_true, if_true]
        exact hs₁ x hx y ⟨hy, h⟩
      · simp only [Protocol.eval, h, decide_false, Bool.false_eq_true, if_false]
        exact hs₀ x hx y ⟨hy, h⟩
    · simp only [Protocol.depth, Formula.depth]
      omega

end Dev.Walk

theorem chk_walk_protocol {A B O : Type} [Fintype A] [Fintype B] [Fintype O]
    (R : A → B → O → Prop) (hR : IsTotal R) (k : ℕ) (hk₁ : 1 ≤ k)
    (hk : k ≤ min (Fintype.card A) (Fintype.card B)) (Ψ : Formula (SolvableRect k R))
    (hzero : ∀ x : A, Ψ.eval rectFn (Sum.inl x) = false)
    (hone : ∀ y : B, Ψ.eval rectFn (Sum.inr y) = true) :
    ∃ P : Protocol A B O, P.SolvesOn R Set.univ Set.univ ∧
      P.depth ≤ Ψ.depth + max (CC (OneOut k R)) (Nat.clog 2 (Fintype.card O)) := by
  refine Dev.Walk.walk_aux R k _ ?_ Ψ Set.univ Set.univ (fun x _ => hzero x) (fun y _ => hone y)
  intro r
  exact r.2

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_walk_protocol := @OneOfManyCC.chk_walk_protocol
