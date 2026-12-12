-- Prove2me | solution 1 for MeloNoisyFermion.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:22:43.561957+00:00
-- url     : https://prove2.me/submissions/9d2b8889-ee08-474d-bc8c-2240961667cd

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

theorem solution (d : ℕ) (Z : Matrix (Fin d) (Fin d) ℂ) (hZ : Z.IsHermitian) :
    Z.PosSemidef ↔
      (Matrix.fromBlocks (Z.map Complex.re) (-(Z.map Complex.im)) (Z.map Complex.im)
        (Z.map Complex.re)).PosSemidef := by
  have key : ∀ (a b : Fin d → ℝ), 
      star (Sum.elim a b) ⬝ᵥ (Matrix.fromBlocks (Z.map Complex.re) (-(Z.map Complex.im)) (Z.map Complex.im)
        (Z.map Complex.re)) *ᵥ (Sum.elim a b) =
      (star (fun i => (a i : ℂ) + (b i : ℂ) * Complex.I) ⬝ᵥ Z *ᵥ (fun i => (a i : ℂ) + (b i : ℂ) * Complex.I)).re := by
    intro a b
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks, Complex.re_sum, Finset.mul_sum, Finset.sum_add_distrib, mul_add, add_mul, sub_eq_add_neg]
  have hre : ∀ i j, (Z j i).re = (Z i j).re := by
    intro i j
    have := congrFun (congrFun hZ.eq i) j
    simp [conjTranspose_apply] at this
    rw [← this]; simp
  have him : ∀ i j, (Z j i).im = -(Z i j).im := by
    intro i j
    have := congrFun (congrFun hZ.eq i) j
    simp [conjTranspose_apply] at this
    rw [← this]; simp
  have hsa : ∀ x : Fin d → ℂ, star (star x ⬝ᵥ Z *ᵥ x) = star x ⬝ᵥ Z *ᵥ x := by
    intro x
    have h := hZ.eq
    conv_lhs => rw [star_dotProduct, star_star, Matrix.star_mulVec, h]
    exact (Matrix.dotProduct_mulVec _ _ _).symm
  constructor
  · intro hP
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · unfold Matrix.IsHermitian
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [conjTranspose_apply, Matrix.fromBlocks]
      · exact hre i j
      · exact him i j
      · rw [him i j]; ring
      · exact hre i j
    · intro y
      have := key (y ∘ Sum.inl) (y ∘ Sum.inr)
      rw [Sum.elim_comp_inl_inr] at this
      rw [this]
      have h0 := hP.dotProduct_mulVec_nonneg (fun i => ((y (Sum.inl i) : ℝ) : ℂ) + ((y (Sum.inr i) : ℝ) : ℂ) * Complex.I)
      exact (Complex.le_def.mp h0).1
  · intro hT
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hZ, fun x => ?_⟩
    have h := hT.dotProduct_mulVec_nonneg (Sum.elim (fun i => (x i).re) (fun i => (x i).im))
    rw [key] at h
    have hx : (fun i => (((x i).re : ℝ) : ℂ) + (((x i).im : ℝ) : ℂ) * Complex.I) = x := by
      funext i; exact Complex.re_add_im (x i)
    rw [hx] at h
    have hs := hsa x
    refine Complex.le_def.mpr ⟨by simpa using h, ?_⟩
    have := congrArg Complex.im hs
    simp at this ⊢
    linarith
