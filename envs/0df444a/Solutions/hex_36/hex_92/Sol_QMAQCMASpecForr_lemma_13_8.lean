-- Prove2me | solution 1 for QMAQCMASpecForr.lemma_13_8
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T18:39:09.016073+00:00
-- url     : https://prove2.me/submissions/f68b0dec-cfd9-4b0f-b224-9c6681d36869

import Mathlib

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- Disproof of Lemma 13.8 as formalized: with `t = 0` and `ε = -1` the left side is `0` while
the right side is `(0 choose 0) * (-1)^1 = -1`. -/
theorem solution : ¬ (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℕ → (H →L[ℂ] H)) (hP : ∀ k, IsStarProjection (P k)) (hmono : ∀ k, P k ≤ P (k + 1))
    (t : ℕ) (A : Fin t → (H →L[ℂ] H)) (hA : ∀ i, ‖A i‖ ≤ 1) (ε : ℝ)
    (hleak : ∀ i a b, ‖(1 - P (a + b)) * A i * P a‖ ≤ ε ^ (b + 1)) (lam : ℕ) (ψ : H)
    (hψ : ‖ψ‖ = 1) (h0 : P 0 ψ = ψ),
    ‖(1 - P lam) (((List.finRange t).reverse.map A).prod ψ)‖ ≤
      ((t + lam).choose (t - 1) : ℝ) * ε ^ (lam + 1)) := by
  intro h
  have key := @h ℂ _ _ _ (fun _ => 1) (fun _ => IsStarProjection.one _) (fun _ => le_refl _) 0
    (fun i => i.elim0) (fun i => i.elim0) (-1) (fun i => i.elim0) 0 1 (by simp) (by simp)
  norm_num at key
