-- Prove2me | solution 1 for LiCriterion.li_equiv_from_sum_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:01:35.867845+00:00
-- url     : https://prove2.me/submissions/089b0c96-ef5e-40a5-b8a3-8b93b336c6dd

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_28.hex_97.Thm_LiCriterion_norm_sq_eq_to_re_half
import Theorems.hex_fb.hex_12.Thm_LiCriterion_positivity_implies_RH
import Theorems.hex_8a.hex_ad.Thm_LiCriterion_summable_Li_paired_summand_of_genus_one
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
namespace LiCriterion
private lemma one_sub_zpow_unitCircle_nonneg (a : ℂ) (ha : ‖a‖ = 1) (n : ℕ) :
    0 ≤ (1 - a ^ (-(n+1 : ℤ))).re := by
  -- For any complex z, Re z ≤ ‖z‖. Hence (1 - z).re = 1 - Re z ≥ 1 - ‖z‖.
  -- For ‖a‖ = 1 we have ‖a ^ (-(n+1))‖ = 1, whence the claim.
  have hRe_le : (a ^ (-(n+1 : ℤ))).re ≤ ‖a ^ (-(n+1 : ℤ))‖ := Complex.re_le_norm _
  have hnorm : ‖a ^ (-(n+1 : ℤ))‖ = 1 := by
    rw [norm_zpow]
    simp [ha]
  -- Now 0 ≤ 1 - Re(a ^ (-(n+1))) since Re ≤ norm and the norm is 1.
  have : 0 ≤ 1 - (a ^ (-(n+1 : ℤ))).re := by
    rw [sub_nonneg]
    calc 1 = ‖a ^ (-(n+1 : ℤ))‖ := by rw [hnorm]
         _ ≥ (a ^ (-(n+1 : ℤ))).re := hRe_le
  simpa [Complex.sub_re, one_re] using this
private lemma re_tsum_nonneg_of_nonneg_terms
    (f : NontrivialZero → ℂ) (hS : Summable f)
    (hnn : ∀ ρ : NontrivialZero, 0 ≤ (f ρ).re) :
    0 ≤ (∑' ρ : NontrivialZero, f ρ).re := by
  -- The real part is a continuous linear map, so it commutes with tsum
  rw [Complex.re_tsum hS]
  -- Now we have: ∑' ρ, (f ρ).re ≥ 0
  -- This follows from tsum_nonneg since all terms are non-negative
  exact tsum_nonneg hnn
private lemma unitCircle_of_re_half (ρ : NontrivialZero)
    (hRH : ρ.val.re = 1 / 2) : ‖1 - 1 / (ρ.val)‖ = 1 := by
  have hρ : (ρ.val) ≠ 0 := NontrivialZero.ne_zero ρ
  have hfrac : 1 - 1/(ρ.val) = ((ρ.val) - 1)/(ρ.val) := by field_simp [hρ]
  have h0 : ‖(ρ.val)‖ ≠ 0 := norm_ne_zero_iff.mpr hρ
  have hsq : ‖(ρ.val) - 1‖^2 = ‖(ρ.val)‖^2 := (norm_sq_eq_to_re_half (ρ.val)).mpr hRH
  have hnorm_eq : ‖(ρ.val) - 1‖ = ‖(ρ.val)‖ := by
    have hsqrt_eq : √(‖(ρ.val) - 1‖ ^ 2) = √(‖(ρ.val)‖ ^ 2) := by rw [hsq]
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] using hsqrt_eq
  have h1 : ‖1 - (ρ.val)⁻¹‖ = ‖((ρ.val) - 1)/(ρ.val)‖ := by
    have : 1 - (ρ.val)⁻¹ = ((ρ.val) - 1)/(ρ.val) := by field_simp [hρ]
    simp [this]
  have h2 : ‖((ρ.val) - 1)/(ρ.val)‖ = ‖(ρ.val) - 1‖ / ‖(ρ.val)‖ := by simp
  have hcomb : ‖1 - (ρ.val)⁻¹‖ = ‖(ρ.val) - 1‖ / ‖(ρ.val)‖ := h1.trans h2
  have hgoal' : ‖1 - (ρ.val)⁻¹‖ = 1 := by simp [hcomb, hnorm_eq, h0]
  simpa [one_div] using hgoal'
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun (ρ : NontrivialZero) => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (Hsum : ∀ n : ℕ,
      taylorCoeff riemannXi n
        = (2⁻¹ : ℂ) * ∑' ρ : NontrivialZero, liPairedSummand n ρ) :
    (∀ s : ℂ, riemannZeta s = 0 → (0 < s.re ∧ s.re < 1) → s.re = 1/2) ↔
    (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re) := by
  constructor
  · -- RH ⇒ λₙ ≥ 0
    intro hRH n
    have hsum := Hsum n
    -- Termwise nonnegativity of real parts
    have hterm : ∀ ρ : NontrivialZero,
        0 ≤ (liPairedSummand n ρ).re := by
      intro ρ
      have hA : 0 ≤ (liSummand n ρ).re := by
        -- RH gives Re(ρ) = 1/2 for nontrivial zeros
        have hRHρ : (ρ.val).re = 1/2 := by
          exact hRH ρ.val (by simpa using ρ.property.1) ⟨ρ.property.2.1, ρ.property.2.2⟩
        -- Unit circle for a = 1 - 1/ρ
        have hunit : ‖1 - 1/(ρ.val)‖ = 1 := unitCircle_of_re_half ρ hRHρ
        -- Apply integer-exponent variant
        simpa [liSummand] using
          (one_sub_zpow_unitCircle_nonneg (1 - 1/(ρ.val)) (by simpa using hunit) n)
      have hA' : 0 ≤ (liSummand n (pairedZero ρ)).re := by
        have hRHρ : ((pairedZero ρ).val).re = 1/2 := by
          exact hRH (pairedZero ρ).val (by simpa using (pairedZero ρ).property.1)
            ⟨(pairedZero ρ).property.2.1, (pairedZero ρ).property.2.2⟩
        have hunit : ‖1 - 1 / ((pairedZero ρ).val)‖ = 1 :=
          unitCircle_of_re_half (pairedZero ρ) hRHρ
        simpa [liSummand] using
          (one_sub_zpow_unitCircle_nonneg (1 - 1/((pairedZero ρ).val)) (by simpa using hunit) n)
      have : 0 ≤ (liSummand n ρ).re + (liSummand n (pairedZero ρ)).re := add_nonneg hA hA'
      simpa [liPairedSummand, Complex.add_re] using this
    -- Summability of the paired Li summand.
    have hsumbl : Summable (fun ρ : NontrivialZero => liPairedSummand n ρ) :=
      summable_Li_paired_summand_of_genus_one hgenus n
    -- Real-part nonnegativity of the total sum
    have hnonneg : 0 ≤ (∑' ρ : NontrivialZero,
        liPairedSummand n ρ).re :=
      re_tsum_nonneg_of_nonneg_terms _ hsumbl hterm
    -- Conclude λₙ.re ≥ 0 from the sum formula and the `1/2` scaling.
    have hhalf : 0 ≤ (2⁻¹ : ℝ) := by norm_num
    have hscale :
        0 ≤ ((2⁻¹ : ℂ) * (∑' ρ : NontrivialZero, liPairedSummand n ρ)).re := by
      simpa [Complex.mul_re] using mul_nonneg hhalf hnonneg
    simpa [hsum] using hscale
  · -- λₙ ≥ 0 ⇒ RH
    intro hpos s hζ hstrip
    exact positivity_implies_RH hpos s hζ hstrip
end LiCriterion
