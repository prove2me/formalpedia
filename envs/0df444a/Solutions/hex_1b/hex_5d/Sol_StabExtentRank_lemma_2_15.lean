-- Prove2me | solution 1 for StabExtentRank.lemma_2_15
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-07T22:12:09.442345+00:00
-- url     : https://prove2.me/submissions/89f7a865-21cc-450b-be53-44c16bc2827f

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_d7.hex_55.Def_StabExtentRank_Functions

-- Alexander Richard Towell (queelius), with Antigravity/Gemini assistance.
-- Formalizes `StabExtentRank.lemma_2_15` (1b5d7e1f-fa4f-5fe6-89b8-42d84385a12a).

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 2.15 (Elementary function-norm inequalities; arXiv:2610.06819v1, p. 10). -/
theorem lemma_2_15 (n : ℕ) (f g : (Fin n → ZMod 2) → ℂ) :
    ‖fnInner f g‖ ≤ fnNorm2 f * fnNorm2 g ∧
    ((2 : ℝ) ^ n)⁻¹ * fnNormInf f ^ 2 ≤ fnNorm2 f ^ 2 ∧
    fnNorm2 f ^ 2 ≤ fnNormInf f ^ 2 ∧
    fnNorm2 f ^ 2 ≤ ((fnSupp f).card / (2 : ℝ) ^ n) * fnNormInf f ^ 2 := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2ni : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := inv_pos.mpr h2n
  have hsum_nn : ∀ h : (Fin n → ZMod 2) → ℂ, 0 ≤ ∑ x, ‖h x‖ ^ 2 :=
    fun h => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hfn2_sq : ∀ h : (Fin n → ZMod 2) → ℂ, fnNorm2 h ^ 2 = ((2 : ℝ) ^ n)⁻¹ * ∑ x, ‖h x‖ ^ 2 :=
    fun h => Real.sq_sqrt (mul_nonneg h2ni.le (hsum_nn h))
  have hinf_ge : ∀ x, ‖f x‖ ≤ fnNormInf f := by
    intro x; unfold fnNormInf; exact le_ciSup (Set.finite_range (fun y : Fin n → ZMod 2 => ‖f y‖)).bddAbove x
  have hinf_nn : 0 ≤ fnNormInf f := le_trans (norm_nonneg _) (hinf_ge 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Cauchy-Schwarz |⟨f, g⟩| ≤ ‖f‖₂ ‖g‖₂
    have h1 : ‖fnInner f g‖ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x, ‖f x‖ * ‖g x‖ := by
      unfold fnInner
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_left ?_ h2ni.le
      calc ‖∑ x, conj (f x) * g x‖
          ≤ ∑ x, ‖conj (f x) * g x‖ := norm_sum_le _ _
        _ = ∑ x, ‖f x‖ * ‖g x‖ := Finset.sum_congr rfl fun x _ => by
            rw [norm_mul, RCLike.norm_conj]
    have hcs : (∑ x, ‖f x‖ * ‖g x‖) ^ 2 ≤ (∑ x, ‖f x‖ ^ 2) * (∑ x, ‖g x‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖f x‖) (fun x => ‖g x‖)
    have hsq : (((2 : ℝ) ^ n)⁻¹ * ∑ x, ‖f x‖ * ‖g x‖) ^ 2 ≤ (fnNorm2 f * fnNorm2 g) ^ 2 := by
      rw [mul_pow, mul_pow, hfn2_sq f, hfn2_sq g]
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((2 : ℝ) ^ n)⁻¹)
      linarith
    have hsqrt := Real.le_sqrt_of_sq_le hsq
    have hnn : 0 ≤ fnNorm2 f * fnNorm2 g := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_sq hnn] at hsqrt
    exact le_trans h1 hsqrt
  · -- Part 2: 2^{-n} ‖f‖_∞² ≤ ‖f‖₂²
    rw [hfn2_sq f]
    obtain ⟨x₀, hx₀⟩ := exists_eq_ciSup_of_finite (f := fun x : Fin n → ZMod 2 => ‖f x‖)
    refine mul_le_mul_of_nonneg_left ?_ h2ni.le
    change (⨆ x, ‖f x‖) ^ 2 ≤ _
    rw [← hx₀]
    exact Finset.single_le_sum (f := fun x => ‖f x‖ ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ x₀)
  · -- Part 3: ‖f‖₂² ≤ ‖f‖_∞²
    rw [hfn2_sq f]
    have hle : ∑ x : Fin n → ZMod 2, ‖f x‖ ^ 2 ≤ ∑ _x : Fin n → ZMod 2, fnNormInf f ^ 2 :=
      Finset.sum_le_sum fun x _ => sq_le_sq' (by linarith [norm_nonneg (f x)]) (hinf_ge x)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hle
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ x, ‖f x‖ ^ 2
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * fnNormInf f ^ 2) := mul_le_mul_of_nonneg_left hle h2ni.le
      _ = fnNormInf f ^ 2 := by field_simp
  · -- Part 4: ‖f‖₂² ≤ (|supp f| / 2^n) ‖f‖_∞²
    rw [hfn2_sq f]
    have hsupp : ∑ x, ‖f x‖ ^ 2 = ∑ x ∈ fnSupp f, ‖f x‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [fnSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
      simp [hx]
    rw [hsupp]
    have hle : ∑ x ∈ fnSupp f, ‖f x‖ ^ 2 ≤ ∑ _x ∈ fnSupp f, fnNormInf f ^ 2 :=
      Finset.sum_le_sum fun x _ => sq_le_sq' (by linarith [norm_nonneg (f x)]) (hinf_ge x)
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    calc ((2 : ℝ) ^ n)⁻¹ * ∑ x ∈ fnSupp f, ‖f x‖ ^ 2
        ≤ ((2 : ℝ) ^ n)⁻¹ * ((fnSupp f).card * fnNormInf f ^ 2) := mul_le_mul_of_nonneg_left hle h2ni.le
      _ = ((fnSupp f).card / (2 : ℝ) ^ n) * fnNormInf f ^ 2 := by ring

end StabExtentRank

theorem solution (n : ℕ) (f g : (Fin n → ZMod 2) → ℂ) :
    ‖StabExtentRank.fnInner f g‖ ≤ StabExtentRank.fnNorm2 f * StabExtentRank.fnNorm2 g ∧
    ((2 : ℝ) ^ n)⁻¹ * StabExtentRank.fnNormInf f ^ 2 ≤ StabExtentRank.fnNorm2 f ^ 2 ∧
    StabExtentRank.fnNorm2 f ^ 2 ≤ StabExtentRank.fnNormInf f ^ 2 ∧
    StabExtentRank.fnNorm2 f ^ 2 ≤ ((StabExtentRank.fnSupp f).card / (2 : ℝ) ^ n) * StabExtentRank.fnNormInf f ^ 2 :=
  StabExtentRank.lemma_2_15 n f g
