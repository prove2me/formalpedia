-- Prove2me | solution 1 for IDPDilation.theorem_3_norm_bound_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:52.007923+00:00
-- url     : https://prove2.me/submissions/09f79960-7ac3-4e09-a299-264909606e83

import Mathlib

theorem solution :
    ∃ (n s t Δ : ℕ) (D : Fin n → Matrix (Fin s) (Fin t) ℤ)
      (A : Matrix (Fin t ⊕ (Fin n × Fin s)) (Fin n × Fin t) ℤ),
      (∀ i a b, |D i a b| ≤ Δ) ∧
      (∀ k i k', A (Sum.inl k) (i, k') = if k = k' then 1 else 0) ∧
      (∀ i a i' b, A (Sum.inr (i, a)) (i', b) = if i = i' then D i a b else 0) ∧
      (∃ row, (n + s * Δ : ℤ) < ∑ c, |A row c|) ∧
      (∃ row, ∑ c, |A row c| = (max n (t * Δ) : ℤ)) := by
  refine ⟨1, 1, 3, 1, fun _ _ _ => 1,
    fun r c => match r with
      | Sum.inl k => if k = c.2 then 1 else 0
      | Sum.inr (i, _) => if i = c.1 then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b; simp
  · intro k i k'; rfl
  · intro i a i' b; rfl
  · exact ⟨Sum.inr (0, 0), by decide⟩
  · exact ⟨Sum.inr (0, 0), by decide⟩
