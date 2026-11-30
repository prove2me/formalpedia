-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.top_eigvec_complement_rayleigh
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:38:53.748521+00:00
-- url     : https://prove2.me/submissions/e4e8141c-8507-4077-a7c3-67cb569d55d1

import Mathlib
import Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer
open Matrix
namespace QuantumOnePCA369.PauliPCA.TRaux
open QuantumOnePCA369.PauliPCA
variable {n : Type} [Fintype n] [DecidableEq n]
lemma nsq_re (x : n → ℂ) : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
  simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
lemma nsq_pos (x : n → ℂ) (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  rw [nsq_re]
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
lemma nsq_nonneg (x : n → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  rw [nsq_re]; exact Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)
lemma herm_dot (A : Matrix n n ℂ) (hA : A.IsHermitian) (u w : n → ℂ) :
    star u ⬝ᵥ (A *ᵥ w) = star (A *ᵥ u) ⬝ᵥ w := by
  rw [star_mulVec, hA.eq, ← dotProduct_mulVec]
theorem compl_rayleigh (A : Matrix n n ℂ) (hA : A.IsHermitian) (h1 : 1 < Fintype.card n)
    (φ : n → ℂ) (hφ : φ ≠ 0)
    (heig : A *ᵥ φ = (hA.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • φ)
    (hgap : hA.eigenvalues₀ ⟨1, h1⟩ < hA.eigenvalues₀ ⟨0, by omega⟩)
    (y : n → ℂ) (hy : star φ ⬝ᵥ y = 0) :
    (star y ⬝ᵥ (A *ᵥ y)).re ≤ hA.eigenvalues₀ ⟨1, h1⟩ * (star y ⬝ᵥ y).re := by
  set l0 := hA.eigenvalues₀ ⟨0, by omega⟩
  set l1 := hA.eigenvalues₀ ⟨1, h1⟩
  by_contra hcon
  push Not at hcon
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at hcon
  have hyφ : star y ⬝ᵥ φ = 0 := by
    have : star (star φ ⬝ᵥ y) = star y ⬝ᵥ φ := by
      rw [star_dotProduct, star_star]
    rw [← this, hy, star_zero]
  have c1 : star φ ⬝ᵥ (A *ᵥ y) = 0 := by
    rw [herm_dot A hA, heig, star_smul, smul_dotProduct, hy, smul_zero]
  have c2 : star y ⬝ᵥ (A *ᵥ φ) = 0 := by
    rw [heig, dotProduct_smul, hyφ, smul_zero]
  set V : Submodule ℂ (n → ℂ) := Submodule.span ℂ {φ, y}
  have hli : LinearIndependent ℂ ![φ, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1' := congrArg (fun z => star φ ⬝ᵥ z) hst
    simp only [dotProduct_add, dotProduct_smul, hy, smul_zero, add_zero, dotProduct_zero] at h1'
    have hpos := nsq_pos φ hφ
    have hs : s = 0 := by
      rcases (smul_eq_zero.1 h1') with h | h
      · exact h
      · exact absurd (by rw [h]; simp) (ne_of_gt hpos)
    refine ⟨hs, ?_⟩
    rw [hs, zero_smul, zero_add] at hst
    exact (smul_eq_zero.1 hst).resolve_right hy0
  have hdim : Module.finrank ℂ V = 2 := by
    have := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at this
    have hr : Set.range ![φ, y] = {φ, y} := by
      ext z; simp [eq_comm]; tauto
    rw [hr] at this
    exact this
  obtain ⟨hcf, -⟩ := hermitian_courant_fischer A hA ⟨1, h1⟩
  obtain ⟨x, hxV, hx0, hx⟩ := hcf V (by rw [hdim])
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hxV
  have hq : (star (a • φ + b • y) ⬝ᵥ (A *ᵥ (a • φ + b • y))).re =
      Complex.normSq a * (l0 * (star φ ⬝ᵥ φ).re) + Complex.normSq b * (star y ⬝ᵥ (A *ᵥ y)).re := by
    have e : star (a • φ + b • y) ⬝ᵥ (A *ᵥ (a • φ + b • y)) =
        (star a * a) * (star φ ⬝ᵥ (A *ᵥ φ)) + (star b * b) * (star y ⬝ᵥ (A *ᵥ y)) := by
      simp only [star_add, star_smul, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, c1, c2, smul_eq_mul]
      ring
    rw [e, heig, dotProduct_smul, smul_eq_mul]
    have hφr : (star φ ⬝ᵥ φ).im = 0 := by
      simp [dotProduct, Complex.im_sum, Complex.mul_im]
      apply Finset.sum_eq_zero; intro i _; ring
    have hyr : (star y ⬝ᵥ (A *ᵥ y)).im = 0 := by
      simpa using hA.im_star_dotProduct_mulVec_self y
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply, hφr, hyr]
    ring
  have hn : (star (a • φ + b • y) ⬝ᵥ (a • φ + b • y)).re =
      Complex.normSq a * (star φ ⬝ᵥ φ).re + Complex.normSq b * (star y ⬝ᵥ y).re := by
    have e : star (a • φ + b • y) ⬝ᵥ (a • φ + b • y) =
        (star a * a) * (star φ ⬝ᵥ φ) + (star b * b) * (star y ⬝ᵥ y) := by
      simp only [star_add, star_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, hy, hyφ, smul_eq_mul]
      ring
    rw [e]
    have hφr : (star φ ⬝ᵥ φ).im = 0 := by
      simp [dotProduct, Complex.im_sum, Complex.mul_im]
      apply Finset.sum_eq_zero; intro i _; ring
    have hyr : (star y ⬝ᵥ y).im = 0 := by
      simp [dotProduct, Complex.im_sum, Complex.mul_im]
      apply Finset.sum_eq_zero; intro i _; ring
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply, hφr, hyr]
    ring
  rw [hq, hn] at hx
  have hφp := nsq_pos φ hφ
  have hyp := nsq_pos y hy0
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; obtain ⟨rfl, rfl⟩ := h; simp at hx0
  rcases hab with ha | hb
  · have := Complex.normSq_pos.2 ha
    nlinarith [Complex.normSq_nonneg b, mul_pos this (mul_pos (sub_pos.2 hgap) hφp)]
  · have := Complex.normSq_pos.2 hb
    nlinarith [Complex.normSq_nonneg a, mul_pos this (sub_pos.2 hcon),
      mul_nonneg (Complex.normSq_nonneg a) (mul_nonneg (sub_pos.2 hgap).le hφp.le)]
end QuantumOnePCA369.PauliPCA.TRaux
open Matrix in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (h1 : 1 < Fintype.card n) (φ : n → ℂ), φ ≠ 0 → A *ᵥ φ = (hA.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • φ → hA.eigenvalues₀ ⟨1, h1⟩ < hA.eigenvalues₀ ⟨0, by omega⟩ → ∀ y : n → ℂ, star φ ⬝ᵥ y = 0 → (star y ⬝ᵥ (A *ᵥ y)).re ≤ hA.eigenvalues₀ ⟨1, h1⟩ * (star y ⬝ᵥ y).re := by
  intro n _ _ A hA h1 φ hφ heig hgap y hy
  exact QuantumOnePCA369.PauliPCA.TRaux.compl_rayleigh A hA h1 φ hφ heig hgap y hy
