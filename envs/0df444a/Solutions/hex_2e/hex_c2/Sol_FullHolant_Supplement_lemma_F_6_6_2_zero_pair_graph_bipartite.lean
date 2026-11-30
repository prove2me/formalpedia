-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_6_2_zero_pair_graph_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:52.83733+00:00
-- url     : https://prove2.me/submissions/72f8e02d-2cd9-4d2d-b51d-d4e9488cd5fd

import Mathlib

set_option autoImplicit false

theorem solution {n : ℕ} (f : (Fin n → Bool) → ℂ) (x₀ : Fin n → Bool) (hx₀ : f x₀ ≠ 0) :
    ∀ i j : Fin n,
      Relation.ReflTransGen (fun a b : Fin n => ∀ x, f x ≠ 0 → x a ≠ x b) i j →
      (∀ x, f x ≠ 0 → (x i = x j ↔ x₀ i = x₀ j)) ∧
      ((∀ x, f x ≠ 0 → x i ≠ x j) ↔ x₀ i ≠ x₀ j) := by
  intro i j hij
  have key : ∀ x, f x ≠ 0 → (x i = x j ↔ x₀ i = x₀ j) := by
    induction hij with
    | refl => intro x _; simp
    | tail _ hbc ih =>
      intro x hx
      have h1 := ih x hx
      have h2 := hbc x hx
      have h3 := hbc x₀ hx₀
      revert h1 h2 h3
      cases x i <;> cases x₀ i <;> cases x _ <;> cases x₀ _ <;> cases x _ <;> cases x₀ _ <;> simp
  refine ⟨key, ?_, ?_⟩
  · intro h; exact h x₀ hx₀
  · intro h x hx hxe
    exact h ((key x hx).mp hxe)
