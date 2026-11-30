-- Prove2me | solution 1 for IDPDilation.lemma_25_bookkeeping
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:24:30.188255+00:00
-- url     : https://prove2.me/submissions/11c686c1-7a5a-4ac1-b43b-a54eed61616f

import Mathlib

theorem solution {m k N' N'' : ℕ} (hk : 1 ≤ k) (hN' : 1 ≤ N') (c : Fin (m + 1) → ℤ)
    (hc : c 0 = (k : ℤ) * N'' * N')
    (ehat : Fin (k - 1) → Fin N'' → Fin (m + 1) → ℤ) (he : ∀ i j, ehat i j 0 = N') :
    (∀ t : ℕ, t < (k - 1) * N'' → (N'' : ℤ) ≤ c 0 - (t : ℤ) * N') ∧
    (∀ i, (∑ j, ehat i j) 0 = (N'' : ℤ) * N') ∧
    (c - ∑ i, ∑ j, ehat i j) 0 = (N'' : ℤ) * N' ∧
    (∑ i, ∑ j, ehat i j) + (c - ∑ i, ∑ j, ehat i j) = c := by
  have hblk : ∀ i, (∑ j, ehat i j) 0 = (N'' : ℤ) * N' := by
    intro i
    rw [Finset.sum_apply]
    simp [he]
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [Nat.cast_sub hk]; ring
  refine ⟨?_, hblk, ?_, by abel⟩
  · intro t ht
    rw [hc]
    have h1 : (t : ℤ) + 1 ≤ ((k - 1 : ℕ) : ℤ) * N'' := by exact_mod_cast ht
    rw [hk1] at h1
    have hN1 : (1 : ℤ) ≤ N' := by exact_mod_cast hN'
    have hN'' : (0 : ℤ) ≤ N'' := by positivity
    nlinarith
  · rw [Pi.sub_apply, Finset.sum_apply, hc]
    simp only [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hk1]; ring
