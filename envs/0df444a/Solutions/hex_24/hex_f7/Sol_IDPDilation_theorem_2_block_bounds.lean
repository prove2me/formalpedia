-- Prove2me | solution 1 for IDPDilation.theorem_2_block_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:45:19.47863+00:00
-- url     : https://prove2.me/submissions/a3e800e3-b3e7-41bd-abe8-038036b77fab

import Mathlib

theorem solution {n t s : ℕ} (Δ : ℤ) (D : Fin n → Matrix (Fin t) (Fin s) ℤ)
    (hD : ∀ k i j, |D k i j| ≤ Δ) :
    (∀ r, ∑ c, |Matrix.blockDiagonal D r c| ≤ (s : ℤ) * Δ) ∧
    (Finset.univ.filter (fun rc : (Fin t × Fin n) × (Fin s × Fin n) =>
        Matrix.blockDiagonal D rc.1 rc.2 ≠ 0)).card ≤ n * t * s := by
  classical
  constructor
  · rintro ⟨i, k⟩
    rw [Fintype.sum_prod_type]
    have hin : ∀ j : Fin s, ∑ k' : Fin n, |Matrix.blockDiagonal D (i, k) (j, k')| = |D k i j| := by
      intro j
      rw [Finset.sum_eq_single k]
      · simp [Matrix.blockDiagonal_apply_eq]
      · intro k' _ hk'
        rw [Matrix.blockDiagonal_apply_ne D i j (Ne.symm hk')]; simp
      · simp
    rw [Finset.sum_congr rfl (fun j _ => hin j)]
    calc ∑ j : Fin s, |D k i j| ≤ ∑ _j : Fin s, Δ := Finset.sum_le_sum (fun j _ => hD k i j)
      _ = (s : ℤ) * Δ := by simp
  · have hsub : Finset.univ.filter (fun rc : (Fin t × Fin n) × (Fin s × Fin n) =>
        Matrix.blockDiagonal D rc.1 rc.2 ≠ 0) ⊆
        (Finset.univ : Finset (Fin t × Fin s × Fin n)).image
          (fun x => ((x.1, x.2.2), (x.2.1, x.2.2))) := by
      rintro ⟨⟨i, k⟩, ⟨j, k'⟩⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      by_cases hk : k = k'
      · subst hk
        exact Finset.mem_image.mpr ⟨(i, j, k), Finset.mem_univ _, rfl⟩
      · exact absurd (Matrix.blockDiagonal_apply_ne D i j hk) h
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin t × Fin s × Fin n)).card := Finset.card_image_le
      _ = n * t * s := by simp [Finset.card_univ]; ring
