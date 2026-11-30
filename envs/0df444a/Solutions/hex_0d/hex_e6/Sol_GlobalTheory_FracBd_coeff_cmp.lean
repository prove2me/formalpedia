-- Prove2me | solution 1 for GlobalTheory.FracBd.coeff_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:32:36.563907+00:00
-- url     : https://prove2.me/submissions/50b78360-b5ed-4995-955f-a2146620112f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators
import Theorems.hex_e3.hex_7c.Thm_GlobalTheory_FracBd_shift_hasQ
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_d8.Thm_GlobalTheory_QFam_HasQ_coeff_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
open GlobalTheory.QFam
namespace GlobalTheory.FracBd
theorem _root_.solution {N : ℕ} (hN : 0 < N) {g : ℍ → ℂ} {k k' : ℤ} {A B : ℕ → ℂ}
    (hA : HasQ N (fun τ => g τ * ee (-((k : ℂ) / N) * (τ : ℂ))) A)
    (hB : HasQ N (fun τ => g τ * ee (-((k' : ℂ) / N) * (τ : ℂ))) B) (n : ℕ) :
    B n = 0 ∨ ∃ m, B n = A m := by
  rcases le_total k k' with hk | hk
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k' = k + d := ⟨(k' - k).toNat, by omega⟩
    have hS := shift_hasQ hB d
    have e : (fun τ : ℍ => g τ * ee (-(((k + d : ℤ) : ℂ) / N) * (τ : ℂ)) * ee ((d : ℂ) / N * (τ : ℂ))) =
        fun τ => g τ * ee (-((k : ℂ) / N) * (τ : ℂ)) := by
      funext τ
      simp only [ee]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e] at hS
    have := HasQ.coeff_unique hN hA hS
    right
    refine ⟨n + d, ?_⟩
    rw [this]
    simp
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = k' + d := ⟨(k - k').toNat, by omega⟩
    have hS := shift_hasQ hA d
    have e : (fun τ : ℍ => g τ * ee (-(((k' + d : ℤ) : ℂ) / N) * (τ : ℂ)) * ee ((d : ℂ) / N * (τ : ℂ))) =
        fun τ => g τ * ee (-((k' : ℂ) / N) * (τ : ℂ)) := by
      funext τ
      simp only [ee]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [e] at hS
    have := HasQ.coeff_unique hN hB hS
    rw [this]
    by_cases h : d ≤ n
    · right; exact ⟨n - d, by simp [h]⟩
    · left; simp [h]
end GlobalTheory.FracBd
