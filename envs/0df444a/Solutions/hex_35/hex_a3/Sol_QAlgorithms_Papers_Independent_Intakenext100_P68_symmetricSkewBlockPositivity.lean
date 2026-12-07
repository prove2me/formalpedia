-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P68.symmetricSkewBlockPositivity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:27:25.925102+00:00
-- url     : https://prove2.me/submissions/9ac419e1-927c-48e1-9f0b-d78e70600e78

import Definitions.hex_3c.hex_3f.Def_QAlgorithms_Papers_Independent_Intakenext100_P68

open scoped ComplexOrder Matrix

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)

lemma p68_re_eq {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ ((complexify A + Complex.I • complexify C) *ᵥ z)).re =
      Sum.elim (fun i => (z i).re) (fun i => -(z i).im) ⬝ᵥ
        (Matrix.fromBlocks A C (-C) A *ᵥ Sum.elim (fun i => (z i).re) (fun i => -(z i).im)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [complexify, Complex.mul_re, Complex.mul_im]
  ring

theorem solution {n : ℕ}
    (A C : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = A) (hC : C.transpose = -C) :
    (Matrix.fromBlocks A C C.transpose A).PosSemidef ↔
      (complexify A + Complex.I • complexify C).PosSemidef := by
  have hM : (Matrix.fromBlocks A C C.transpose A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have hH : (complexify A + Complex.I • complexify C).IsHermitian := by
    ext i j
    have h1 := congrFun (congrFun hA i) j
    have h2 := congrFun (congrFun hC i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1 h2
    apply Complex.ext <;> simp [complexify, h1, h2]
  rw [hC, Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hM' : (Matrix.fromBlocks A C (-C) A).IsHermitian := hC ▸ hM
  refine ⟨fun ⟨_, h⟩ => ⟨hH, fun z => ?_⟩, fun ⟨_, h⟩ => ⟨hM', fun v => ?_⟩⟩
  · have him : (star z ⬝ᵥ ((complexify A + Complex.I • complexify C) *ᵥ z)).im = 0 := by
      exact hH.im_star_dotProduct_mulVec_self z
    refine Complex.nonneg_iff.mpr ⟨?_, him.symm⟩
    rw [p68_re_eq]
    simpa using h (Sum.elim (fun i => (z i).re) (fun i => -(z i).im))
  · let z : Fin n → ℂ := fun i => ⟨v (Sum.inl i), -v (Sum.inr i)⟩
    have hv : v = Sum.elim (fun i => (z i).re) (fun i => -(z i).im) := by
      funext k; cases k <;> simp [z]
    have := (Complex.nonneg_iff.mp (h z)).1
    rw [p68_re_eq, ← hv] at this
    simpa using this
