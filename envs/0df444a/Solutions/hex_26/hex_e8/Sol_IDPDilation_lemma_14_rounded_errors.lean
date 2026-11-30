-- Prove2me | solution 1 for IDPDilation.lemma_14_rounded_errors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:55.966137+00:00
-- url     : https://prove2.me/submissions/64b7361e-d867-4ade-9cf8-308d11ffc5af

import Mathlib

theorem solution {r : ℕ} {ι : Type} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (v : Fin r → ℤ) (U : ℤ) :
    (∀ w : Fin r → ℤ, ∀ c, ((⌊(w c : ℝ) - (v c : ℝ) / ℓ⌋ : ℤ) : ℝ) =
        ((w c : ℝ) - (v c : ℝ) / ℓ) + ((⌊-(v c : ℝ) / ℓ⌋ : ℝ) + (v c : ℝ) / ℓ)) ∧
    (∀ w : Fin r → ℤ, (∀ c, |(w c : ℝ) - (v c : ℝ) / ℓ| ≤ U) →
        ∀ c, |⌊(w c : ℝ) - (v c : ℝ) / ℓ⌋| ≤ U) ∧
    (∀ (L : Finset ι) (w : ι → Fin r → ℤ) (c : Fin r),
        ∑ l ∈ L, w l c = ∑ l ∈ L, ⌊(w l c : ℝ) - (v c : ℝ) / ℓ⌋ - (L.card : ℤ) * ⌊-(v c : ℝ) / ℓ⌋) := by
  have key : ∀ (a b : ℤ), ⌊(a : ℝ) - (b : ℝ) / ℓ⌋ = a + ⌊-(b : ℝ) / ℓ⌋ := by
    intro a b
    rw [show (a : ℝ) - (b : ℝ) / ℓ = (a : ℝ) + (-(b : ℝ) / ℓ) by ring, Int.floor_intCast_add]
  refine ⟨?_, ?_, ?_⟩
  · intro w c
    rw [key]; push_cast; ring
  · intro w hw c
    have h := hw c
    rw [abs_le] at h ⊢
    constructor
    · apply Int.le_floor.mpr
      push_cast; linarith [h.1]
    · have h2 := Int.floor_le ((w c : ℝ) - (v c : ℝ) / ℓ)
      have : ((⌊(w c : ℝ) - (v c : ℝ) / ℓ⌋ : ℤ) : ℝ) ≤ (U : ℝ) := by linarith [h.2]
      exact_mod_cast this
  · intro L w c
    simp only [key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
