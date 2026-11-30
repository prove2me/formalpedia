-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_independent_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:32:59.245798+00:00
-- url     : https://prove2.me/submissions/0fec0f35-a18f-4425-b1e3-abfecd2416f5

import Mathlib
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegral
import Mathlib
import Definitions.hex_5d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegralStatement
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_const_mul_setLIntegral_eq_of_slice_measure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (H : Subgroup G) (ν : Measure H) [SFinite ν], MeasurePreserving (fun p : H => p⁻¹) ν ν → ∀ 𝓓₁ 𝓓₂ : Set G, NullMeasurableSet 𝓓₁ μ → NullMeasurableSet 𝓓₂ μ → ∀ c₁ c₂ : ENNReal, (∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓₁} = c₁) → (∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ 𝓓₂} = c₂) → ∀ φ : G → ENNReal, AEMeasurable φ μ → (∀ p ∈ H, ∀ g, φ (p * g) = φ g) → c₂ * ∫⁻ g in 𝓓₁, φ g ∂μ = c₁ * ∫⁻ g in 𝓓₂, φ g ∂μ := by
  first | exact @GlobalTheory.const_mul_setLIntegral_eq_of_slice_measure | exact GlobalTheory.const_mul_setLIntegral_eq_of_slice_measure | (intros; apply GlobalTheory.const_mul_setLIntegral_eq_of_slice_measure <;> assumption)
end _root_.GlobalTheory.T
