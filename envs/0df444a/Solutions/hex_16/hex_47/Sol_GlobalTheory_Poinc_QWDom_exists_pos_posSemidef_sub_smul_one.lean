-- Prove2me | solution 1 for GlobalTheory.Poinc.QWDom.exists_pos_posSemidef_sub_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:39:46.116358+00:00
-- url     : https://prove2.me/submissions/4c59611b-4c21-47f1-8d3f-a015f6cf64f3

import Mathlib
open Matrix

theorem solution {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (A - c • (1 : Matrix n n ℝ)).PosSemidef := by
  have hH := hA.isHermitian
  have hev : ∀ i, 0 < hH.eigenvalues i := hA.eigenvalues_pos
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, one_pos, by
      refine ⟨?_, fun x => ?_⟩
      · exact Subsingleton.elim _ _
      · have : x = 0 := Subsingleton.elim _ _
        simp [this]⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min hH.eigenvalues
    refine ⟨hH.eigenvalues i₀, hev i₀, ?_⟩
    set U : Matrix n n ℝ := (hH.eigenvectorUnitary : Matrix n n ℝ) with hU
    have hUU : U * star U = 1 := by
      have := (hH.eigenvectorUnitary).2.2
      simpa [hU] using this
    have hs : A = U * Matrix.diagonal (fun i => hH.eigenvalues i) * star U := by
      have := hH.spectral_theorem
      simpa [hU, Unitary.conjStarAlgAut_apply, Function.comp_def] using this
    have key : A - hH.eigenvalues i₀ • (1 : Matrix n n ℝ) =
        U * Matrix.diagonal (fun i => hH.eigenvalues i - hH.eigenvalues i₀) * star U := by
      have h1 : hH.eigenvalues i₀ • (1 : Matrix n n ℝ) = U * (hH.eigenvalues i₀ • (1 : Matrix n n ℝ)) * star U := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
      have h2 : Matrix.diagonal (fun i => hH.eigenvalues i - hH.eigenvalues i₀) =
          Matrix.diagonal (fun i => hH.eigenvalues i) - hH.eigenvalues i₀ • (1 : Matrix n n ℝ) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h, Matrix.one_apply]
      rw [h2, Matrix.mul_sub, Matrix.sub_mul, ← hs, ← h1]
    rw [key]
    have hd : (Matrix.diagonal (fun i => hH.eigenvalues i - hH.eigenvalues i₀)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; linarith [hi₀ i]
    have := hd.mul_mul_conjTranspose_same U
    rwa [Matrix.star_eq_conjTranspose]
