-- Prove2me | solution 1 for AffinePSD.Necessity.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:21:24.929768+00:00
-- url     : https://prove2.me/submissions/d7f8642a-ee5b-4afe-81ab-5be9021e9c13

import Mathlib
import Definitions.hex_d5.hex_d4.Def_AffinePSD_Necessity_Cone

open Matrix

namespace AffinePSD.Necessity

/-- A PSD matrix with a zero diagonal entry has zero row and column there. -/
lemma psd_zero_of_diag {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) {i : Fin d}
    (hi : A i i = 0) (j : Fin d) : A j i = 0 ∧ A i j = 0 := by
  have h1 : star (Pi.single i (1 : ℝ)) ⬝ᵥ A *ᵥ Pi.single i 1 = 0 := by
    simp [mulVec_single_one, hi]
  have h2 := (hA.dotProduct_mulVec_zero_iff _).1 h1
  have hc : A j i = 0 := by
    have := congrFun h2 j
    simpa [mulVec_single_one] using this
  refine ⟨hc, ?_⟩
  rw [← hA.1.apply i j, hc, star_zero]

lemma tr_eq_sum {d : ℕ} (x u : Mat d) (O : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (hdiag : Matrix.of x = O * Matrix.diagonal lam * Oᵀ) :
    tr x u = ∑ i, lam i * (Oᵀ * Matrix.of u * O) i i := by
  have h1 : tr x u = (Matrix.of x * Matrix.of u).trace := by
    simp [tr, Matrix.trace, Matrix.mul_apply]
  rw [h1, hdiag, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, ← Matrix.mul_assoc, Matrix.mul_diagonal, mul_comm]

end AffinePSD.Necessity

open AffinePSD.Necessity in
theorem solution {d : ℕ} (x u : Mat d) (hx : PSD x) (hu : PSD u) (r : ℕ) (hr : r ≤ d)
    (O : Matrix (Fin d) (Fin d) ℝ) (hO : Oᵀ * O = 1) (lam : Fin d → ℝ)
    (hlam_pos : ∀ i : Fin d, i.val < d - r → 0 < lam i)
    (hlam_zero : ∀ i : Fin d, d - r ≤ i.val → lam i = 0)
    (hdiag : Matrix.of x = O * Matrix.diagonal lam * Oᵀ) :
    ((mmul u x = 0 ∧ mmul x u = 0) ↔ tr x u = 0) ∧
    (tr x u = 0 ↔
      ((∀ i j : Fin d, (i.val < d - r ∨ j.val < d - r) → (Oᵀ * Matrix.of u * O) i j = 0) ∧
        (Matrix.of fun a b : Fin r =>
          (Oᵀ * Matrix.of u * O) ⟨d - r + a.val, by omega⟩ ⟨d - r + b.val, by omega⟩
          ).PosSemidef)) := by
  set V := Oᵀ * Matrix.of u * O with hV
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hVpsd : V.PosSemidef := by
    have := hu.conjTranspose_mul_mul_same O
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hlam_nn : ∀ i, 0 ≤ lam i := by
    intro i
    by_cases h : i.val < d - r
    · exact (hlam_pos i h).le
    · exact (hlam_zero i (by omega)).ge
  have htr := tr_eq_sum x u O lam hdiag
  -- (ii) ⇒ zero rows and columns
  have hzero : tr x u = 0 →
      ∀ i j : Fin d, (i.val < d - r ∨ j.val < d - r) → V i j = 0 := by
    intro h0
    have hdz : ∀ i : Fin d, i.val < d - r → V i i = 0 := by
      rw [htr] at h0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (hlam_nn i) (hVpsd.diag_nonneg))).1 h0
      intro i hi
      rcases mul_eq_zero.1 (hterm i (Finset.mem_univ _)) with h | h
      · exact absurd h (hlam_pos i hi).ne'
      · exact h
    intro i j hij
    rcases hij with hi | hj
    · exact (psd_zero_of_diag hVpsd (hdz i hi) j).2
    · exact (psd_zero_of_diag hVpsd (hdz j hj) i).1
  -- zero rows and columns ⇒ (ii)
  have hback : (∀ i j : Fin d, (i.val < d - r ∨ j.val < d - r) → V i j = 0) → tr x u = 0 := by
    intro hz
    rw [htr]
    change ∑ i, lam i * V i i = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i.val < d - r
    · rw [hz i i (Or.inl h), mul_zero]
    · rw [hlam_zero i (by omega), zero_mul]
  -- product identities
  have hmm : ∀ a b : Mat d, mmul a b = Matrix.of a * Matrix.of b := by
    intro a b; ext i k; simp [mmul, Matrix.mul_apply]
  refine ⟨⟨fun ⟨_, h2⟩ => ?_, fun h0 => ?_⟩, ⟨fun h0 => ⟨hzero h0, ?_⟩, fun ⟨hz, _⟩ => hback hz⟩⟩
  · have : tr x u = ∑ i, mmul x u i i := by simp [tr, mmul]
    rw [this, h2]; simp
  · have hz := hzero h0
    have hDV : Matrix.diagonal lam * V = 0 := by
      ext i j
      rw [Matrix.diagonal_mul]
      by_cases h : i.val < d - r
      · rw [hz i j (Or.inl h), mul_zero]; rfl
      · rw [hlam_zero i (by omega), zero_mul]; rfl
    have hVD : V * Matrix.diagonal lam = 0 := by
      ext i j
      rw [Matrix.mul_diagonal]
      by_cases h : j.val < d - r
      · rw [hz i j (Or.inr h), zero_mul]; rfl
      · rw [hlam_zero j (by omega), mul_zero]; rfl
    have hU : Matrix.of u = O * V * Oᵀ := by
      rw [hV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hO', Matrix.one_mul, Matrix.mul_assoc,
        hO', Matrix.mul_one]
    have hXU : Matrix.of x * Matrix.of u = 0 := by
      rw [hdiag, hU]
      calc O * Matrix.diagonal lam * Oᵀ * (O * V * Oᵀ)
          = O * (Matrix.diagonal lam * (Oᵀ * O) * V) * Oᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hO, Matrix.mul_one, hDV]; simp
    have hUX : Matrix.of u * Matrix.of x = 0 := by
      rw [hdiag, hU]
      calc O * V * Oᵀ * (O * Matrix.diagonal lam * Oᵀ)
          = O * (V * (Oᵀ * O) * Matrix.diagonal lam) * Oᵀ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hO, Matrix.mul_one, hVD]; simp
    refine ⟨?_, ?_⟩
    · rw [hmm, hUX]; rfl
    · rw [hmm, hXU]; rfl
  · exact hVpsd.submatrix (fun a : Fin r => (⟨d - r + a.val, by omega⟩ : Fin d))
