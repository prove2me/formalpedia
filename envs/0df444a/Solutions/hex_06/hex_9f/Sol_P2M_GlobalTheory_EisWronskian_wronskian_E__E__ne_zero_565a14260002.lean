-- Prove2me | solution 1 for P2M_GlobalTheory_EisWronskian_wronskian_E__E__ne_zero_565a14260002
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:32.859274+00:00
-- url     : https://prove2.me/submissions/edafbbad-9ba6-482a-aee7-3998f346b5ab

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_ed.hex_34.Def_ReciprocityTheory_DualLattices_HasSumNormalizedDeriv
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinWronskianNeZero
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
import Theorems.hex_22.hex_c2.Thm_GlobalTheory_OddFrame_IsMF_mul
import Theorems.hex_46.hex_50.Thm_GlobalTheory_OddFrame_IsMF_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF


section
open UpperHalfPlane hiding I
open Complex ModularForm ModularFormClass MatrixGroups Function Filter EisensteinSeries
open scoped Real Manifold Topology ModularForm
namespace GlobalTheory.EisWronskian
local notation "𝕢" => Periodic.qParam
local notation "D" => Derivative.normalizedDerivOfComplex
private lemma Good.analytic {G : ℍ → ℂ} (hG : Good G) : AnalyticAt ℂ (cuspFunction 1 G) 0 :=
  analyticAt_cuspFunction_zero one_pos hG.1 hG.2.1 hG.2.2
private lemma coeff_of_hasSum {G : ℍ → ℂ} {c : ℕ → ℂ} (hG : Good G)
    (hs : ∀ τ : ℍ, HasSum (fun m ↦ c m • 𝕢 1 τ ^ m) (G τ)) (m : ℕ) :
    (qExpansion 1 G).coeff m = c m := by
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos hG.analytic
    hs).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 G)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (qExpansion 1 G).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using hG.analytic.hasFPowerSeriesAt
  have := congr_arg (fun p ↦ FormalMultilinearSeries.coeff p m) (h1.eq_formalMultilinearSeries h2)
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this.symm
private lemma coeff_Df {w : ℤ} (f : ModularForm 𝒮ℒ w) (m : ℕ) :
    (qExpansion 1 (D f)).coeff m = (m : ℂ) * (qExpansion 1 f).coeff m :=
  coeff_of_hasSum (good_Df f) (hasSum_Df f) m
private lemma qExp_wr : qExpansion 1 wr =
    (2 : ℂ) • (qExpansion 1 E₄ * qExpansion 1 (D E₆)) -
      (3 : ℂ) • (qExpansion 1 E₆ * qExpansion 1 (D E₄)) := by
  have h1 := (good_f E₄).mul (good_Df E₆)
  have h2 := (good_f E₆).mul (good_Df E₄)
  rw [wr, UpperHalfPlane.qExpansion_sub (h1.smul _).analytic (h2.smul _).analytic,
    UpperHalfPlane.qExpansion_smul h1.analytic, UpperHalfPlane.qExpansion_smul h2.analytic,
    UpperHalfPlane.qExpansion_mul (good_f E₄).analytic (good_Df E₆).analytic,
    UpperHalfPlane.qExpansion_mul (good_f E₆).analytic (good_Df E₄).analytic]
private lemma coeff_wr_zero : (qExpansion 1 wr).coeff 0 = 0 := by
  rw [qExp_wr]
  simp [PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff, coeff_Df]
private lemma coeff_wr_one : (qExpansion 1 wr).coeff 1 = -1728 := by
  rw [qExp_wr]
  simp only [map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_succ, coeff_Df, smul_eq_mul]
  norm_num [E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩,
    -PowerSeries.coeff_zero_eq_constantCoeff]
private lemma wr_ne_zero (τ : ℍ) : wr τ ≠ 0 := by
  have hcusp : IsCuspForm wrForm := (isCuspForm_iff_coeffZero_eq_zero _).mpr coeff_wr_zero
  obtain ⟨g, hg⟩ := hcusp
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hgE : (g : ℍ → ℂ) = wr := congrArg DFunLike.coe hg
  have hcΔ : (c • CuspForm.discriminant : ℍ → ℂ) = wr := (congrArg DFunLike.coe hc).trans hgE
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := coeff_wr_one
    rw [← hcΔ, zero_smul, UpperHalfPlane.qExpansion_zero, map_zero] at h
    norm_num at h
  rw [← hcΔ]
  exact mul_ne_zero hc0 (discriminant_ne_zero τ)
end GlobalTheory.EisWronskian
end

set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex ModularForm ModularFormClass MatrixGroups Function Filter EisensteinSeries
open scoped Real Manifold Topology ModularForm
open GlobalTheory GlobalTheory.EisWronskian
local notation "𝕢" => Periodic.qParam
local notation "D" => Derivative.normalizedDerivOfComplex
namespace GlobalTheory.EisWronskian
theorem _root_.solution : ∀ τ : ℍ,
    2 * E₄ τ * deriv (⇑E₆ ∘ ofComplex) τ - 3 * E₆ τ * deriv (⇑E₄ ∘ ofComplex) τ ≠ 0 := by
  intro τ h
  apply wr_ne_zero τ
  simp only [wr, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    Derivative.normalizedDerivOfComplex]
  linear_combination (2 * π * I : ℂ)⁻¹ * h
end GlobalTheory.EisWronskian
