-- Prove2me | solution 1 for GlobalTheory.T.setLIntegral_tsum_unfold_of_cosetRepresentatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:40:15.251051+00:00
-- url     : https://prove2.me/submissions/79d98aff-a367-44d8-b55c-81433186b44a

import Mathlib
import Definitions.hex_38.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetLIntegralTsumUnfoldOfCosetRepresentatives
import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_08.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetLIntegralTsumUnfoldOfCosetRepresentativesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_86.hex_27.Thm_GlobalTheory_ResLine_setLIntegral_tsum_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) (Γ Λ : Subgroup G) [Countable Γ] (T : Set Γ) (𝓕 D : Set G), μ.IsHaarMeasure → Λ ≤ Γ → (∀ γ : Γ, ∃! t, t ∈ T ∧ ((γ * t⁻¹ : Γ) : G) ∈ Λ) → IsFundamentalDomain Γ 𝓕 μ → IsFundamentalDomain Λ D μ → ∀ f : G → ℝ≥0∞, Measurable f → (∀ γ ∈ Λ, ∀ g, f (γ * g) = f g) → ∫⁻ g in 𝓕, ∑' t : T, f (t.1.1 * g) ∂μ = ∫⁻ g in D, f g ∂μ := by
  first | exact @GlobalTheory.ResLine.setLIntegral_tsum_unfold | exact GlobalTheory.ResLine.setLIntegral_tsum_unfold | (intros; apply GlobalTheory.ResLine.setLIntegral_tsum_unfold <;> assumption)
end _root_.GlobalTheory.T
