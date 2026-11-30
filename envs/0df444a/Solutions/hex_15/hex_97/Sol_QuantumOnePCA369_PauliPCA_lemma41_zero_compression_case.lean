-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma41_zero_compression_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:54.038355+00:00
-- url     : https://prove2.me/submissions/aef153ab-789d-448e-b2f7-eef2b6ff71a9

import Mathlib
import Theorems.hex_8f.hex_20.Thm_QuantumOnePCA369_PauliPCA_projected_top_eigenvalue_lower
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.ZCaux
open QuantumOnePCA369.PauliPCA
lemma nsq_nonneg {ι : Type} [Fintype ι] (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  have : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
    simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
  rw [this]; exact Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)
theorem zero_case {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ψhat : ι → ℂ) (lam Δ : ℝ)
    (ν P : Matrix ι ι ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hΔ : 0 < Δ) (hΔl : Δ ≤ lam)
    (hν : ν.PosSemidef) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hzero : P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P = 0) :
    (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re = 1 ∧
      1 - Complex.normSq (star ψhat ⬝ᵥ ψ) ≤
        lam / Δ * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re := by
  have hlam : 0 ≤ lam := hΔ.le.trans hΔl
  have hlpos : 0 < lam := hΔ.trans_le hΔl
  obtain ⟨h1, -⟩ := projected_top_eigenvalue_lower ψ lam 0 ν P hlam hν hPh hPP
  rw [hzero, zero_mulVec, dotProduct_zero, Complex.zero_re] at h1
  set x := (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re
  have hx0 : 0 ≤ x := nsq_nonneg _
  have hx : x = 0 := by
    have : x ^ 2 ≤ 0 := by
      by_contra h; push Not at h; nlinarith
    nlinarith [sq_nonneg x]
  set y := (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re
  have hpy : x + y = 1 := by
    have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, hPP, one_mul, mul_one, one_mul]; abel
    have e1 : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = star ψ ⬝ᵥ (P *ᵥ ψ) := by
      rw [star_mulVec, hPh, ← dotProduct_mulVec, mulVec_mulVec, hPP]
    have e2 : star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ) = star ψ ⬝ᵥ ((1 - P) *ᵥ ψ) := by
      rw [star_mulVec, hQh, ← dotProduct_mulVec, mulVec_mulVec, hQQ]
    simp only [x, y]
    rw [e1, e2, ← Complex.add_re, ← dotProduct_add, ← add_mulVec, add_sub_cancel, one_mulVec, hψ]
    simp
  have hy : y = 1 := by linarith
  refine ⟨hy, ?_⟩
  rw [hy, mul_one]
  have h2 : 1 ≤ lam / Δ := by rw [le_div_iff₀ hΔ]; linarith
  linarith [Complex.normSq_nonneg (star ψhat ⬝ᵥ ψ)]
end QuantumOnePCA369.PauliPCA.ZCaux
open Matrix in
open scoped ComplexOrder in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ψhat : ι → ℂ) (lam Δ : ℝ) (ν P : Matrix ι ι ℂ), star ψ ⬝ᵥ ψ = 1 → 0 < Δ → Δ ≤ lam → ν.PosSemidef → Pᴴ = P → P * P = P → P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P = 0 → (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re = 1 ∧ 1 - Complex.normSq (star ψhat ⬝ᵥ ψ) ≤ lam / Δ * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re := by
  intro ι _ _ ψ ψhat lam Δ ν P hψ hΔ hΔl hν hPh hPP hzero
  exact QuantumOnePCA369.PauliPCA.ZCaux.zero_case ψ ψhat lam Δ ν P hψ hΔ hΔl hν hPh hPP hzero
