-- Prove2me | solution 1 for InterdepComplexity.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:27:54.57004+00:00
-- url     : https://prove2.me/submissions/135d57bb-1c8b-4daf-9e15-c0d92a1dd823

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

set_option autoImplicit false

namespace InterdepComplexity.L45

/-- Szpilrajn: a strict order on a type extends to a strict total order. -/
theorem exists_total_ext {α : Type} (σ : α → α → Prop) (hσ : IsStrictOrder α σ) :
    ∃ L : α → α → Prop, IsStrictTotalOrder α L ∧ ∀ a b, σ a b → L a b := by
  let r : α → α → Prop := fun a b => a = b ∨ σ a b
  have hr : IsPartialOrder α r :=
    { refl := fun a => Or.inl rfl
      trans := by
        rintro a b c (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (hσ.trans _ _ _ h1 h2)
      antisymm := by
        rintro a b (rfl | h1) (h2 | h2)
        · rfl
        · rfl
        · exact h2.symm
        · exact absurd (hσ.trans _ _ _ h1 h2) (hσ.irrefl a) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  refine ⟨fun a b => s a b ∧ a ≠ b, ?_, fun a b h => ⟨hrs a b (Or.inr h), ?_⟩⟩
  · exact
      { trichotomous := by
          intro a b h1 h2
          by_contra hne
          rcases hs.total a b with h | h
          · exact h1 ⟨h, hne⟩
          · exact h2 ⟨h, fun e => hne e.symm⟩
        irrefl := fun a h => h.2 rfl
        trans := by
          rintro a b c ⟨h1, n1⟩ ⟨h2, n2⟩
          refine ⟨hs.trans _ _ _ h1 h2, ?_⟩
          rintro rfl
          exact n1 (hs.antisymm _ _ h1 h2) }
  · rintro rfl; exact hσ.irrefl a h

/-- lexicographic: first by a real key, then by a strict total order -/
theorem lex_total {α : Type} (f : α → ℝ) (L : α → α → Prop) (hL : IsStrictTotalOrder α L) :
    IsStrictTotalOrder α (fun a b => f a < f b ∨ (f a = f b ∧ L a b)) :=
  { trichotomous := by
      intro a b h1 h2
      push Not at h1 h2
      have e : f a = f b := le_antisymm (h2.1) (h1.1)
      exact hL.trichotomous a b (h1.2 e) (h2.2 e.symm)
    irrefl := by
      intro a h
      rcases h with h | h
      · exact lt_irrefl _ h
      · exact hL.irrefl a h.2
    trans := by
      rintro a b c (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
      · exact Or.inl (h1.trans h2)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1 ▸ h2)
      · exact Or.inr ⟨e1.trans e2, hL.trans _ _ _ h1 h2⟩ }

end InterdepComplexity.L45

open InterdepComplexity InterdepComplexity.L45 in
theorem solution {n k : ℕ} (σ : SignalOrders n k)
    (hσ : ∀ i r, IsStrictOrder (Fin k) (σ i r)) :
    (∀ τ : SignalOrders n k, (∀ i r, IsStrictTotalOrder (Fin k) (τ i r)) →
      (∀ i r t t', σ i r t t' → τ i r t t') → HasIntegralVertices (truthfulPolytope τ)) →
    HasIntegralVertices (truthfulPolytope σ) := by
  intro H x hx
  have hxT : x ∈ truthfulPolytope σ := extremePoints_subset hx
  choose L hL hσL using fun i r => exists_total_ext (σ i r) (hσ i r)
  let τ : SignalOrders n k := fun i r t t' =>
    x i (join i t r) < x i (join i t' r) ∨ (x i (join i t r) = x i (join i t' r) ∧ L i r t t')
  have hτ : ∀ i r, IsStrictTotalOrder (Fin k) (τ i r) :=
    fun i r => lex_total (fun t => x i (join i t r)) (L i r) (hL i r)
  have hστ : ∀ i r t t', σ i r t t' → τ i r t t' := by
    intro i r t t' h
    rcases lt_or_eq_of_le (hxT.2.2 i r t t' h) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', hσL i r t t' h⟩
  have hsub : truthfulPolytope τ ⊆ truthfulPolytope σ := by
    intro y hy
    exact ⟨hy.1, hy.2.1, fun i r t t' h => hy.2.2 i r t t' (hστ i r t t' h)⟩
  have hxτ : x ∈ truthfulPolytope τ := by
    refine ⟨hxT.1, hxT.2.1, fun i r t t' h => ?_⟩
    rcases h with h | h
    · exact h.le
    · exact h.1.le
  have hext : x ∈ (truthfulPolytope τ).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hxτ, hx⟩
  exact H τ hτ hστ x hext
