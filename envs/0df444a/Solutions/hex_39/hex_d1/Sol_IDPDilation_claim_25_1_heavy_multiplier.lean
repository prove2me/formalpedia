-- Prove2me | solution 1 for IDPDilation.claim_25_1_heavy_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:07.552605+00:00
-- url     : https://prove2.me/submissions/574e54b3-72a5-440e-aa6e-4abc61e95b3d

import Mathlib



theorem solution {m n ℓ : ℕ} (hℓ : ℓ ≤ m + 1) (N' : ℝ) (hN : 0 < N')
    (lam : Fin ℓ → ℝ) (hl : ∀ i, 0 ≤ lam i)
    (he : ((m : ℝ) + 1) * ((n : ℝ) + 1) * N' ≤ N' * ∑ i, lam i) :
    ∃ i, (n : ℝ) + 1 ≤ lam i := by
  by_contra hc
  push Not at hc
  have hs : (m + 1 : ℝ) * (n + 1) ≤ ∑ i, lam i := by
    have := (mul_le_mul_iff_of_pos_right hN).mp (by linarith [mul_comm N' (∑ i, lam i)] :
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * N' ≤ (∑ i, lam i) * N')
    exact this
  have hlt : ∑ i, lam i < ∑ _i : Fin ℓ, ((n : ℝ) + 1) ∨ ℓ = 0 := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · exact Or.inr h0
    · left
      exact Finset.sum_lt_sum_of_nonempty ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i _ => hc i)
  rcases hlt with hlt | h0
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hℓr : (ℓ : ℝ) ≤ m + 1 := by exact_mod_cast hℓ
    nlinarith
  · subst h0
    simp at hs
    nlinarith
