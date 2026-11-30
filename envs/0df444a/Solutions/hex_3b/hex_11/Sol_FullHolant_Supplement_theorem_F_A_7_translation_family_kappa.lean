-- Prove2me | solution 1 for FullHolant.Supplement.theorem_F_A_7_translation_family_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:30:21.887704+00:00
-- url     : https://prove2.me/submissions/1115ccf4-a0a1-4d7f-9866-5b587eac70c0

import Mathlib

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 400000 in
theorem solution :
    let P : ℕ → ℕ → Finset (ℕ × ℕ) := fun p q =>
      (((List.range 8).filter (fun t => t < t ^^^ (p ^^^ q) ∧ t ≠ p ∧ t ≠ q)).map
        (fun t => (t, t ^^^ (p ^^^ q)))).toFinset
    let nrm : ℕ → ℕ → ℕ × ℕ := fun a b => (min a b, max a b)
    let mate : Finset (ℕ × ℕ) → ℕ → ℕ := fun M u =>
      (M.filter (fun e => e.1 = u)).sum Prod.snd + (M.filter (fun e => e.2 = u)).sum Prod.fst
    let κ : ℕ × ℕ → Finset (ℕ × ℕ) → Finset (ℕ × ℕ) := fun r M =>
      if nrm r.1 r.2 ∈ M then M.erase (nrm r.1 r.2)
      else insert (nrm (mate M r.1) (mate M r.2))
        ((M.erase (nrm r.1 (mate M r.1))).erase (nrm r.2 (mate M r.2)))
    (∀ p < 8, ∀ q < 8, p < q →
        (P p q).card = 3 ∧ ∀ v < 8, v ≠ p → v ≠ q → mate (P p q) v ^^^ v = p ^^^ q) ∧
    (∀ p < 8, ∀ q < 8, ∀ r < 8, ∀ s < 8, p < q → r < s →
        p ≠ r → p ≠ s → q ≠ r → q ≠ s → κ (r, s) (P p q) = κ (p, q) (P r s)) ∧
    (∀ p < 8, ∀ q < 8, ∀ r < 8, ∀ s < 8, p < q → r < s → (p, q) ≠ (r, s) →
        (p = r ∨ p = s ∨ q = r ∨ q = s) → P p q ∩ P r s = ∅) := by
  intro P nrm mate κ
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
