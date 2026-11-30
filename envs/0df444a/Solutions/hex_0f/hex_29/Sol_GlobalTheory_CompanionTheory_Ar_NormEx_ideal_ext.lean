-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.NormEx.ideal_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:30.699498+00:00
-- url     : https://prove2.me/submissions/aea147d3-7310-48c6-919a-a5bd44b9fc95

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_3f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CentreSetDominatingPointStatement
import Definitions.hex_e5.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesRegAtLocalStatement
import Definitions.hex_80.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureFiniteStatement
import Definitions.hex_c2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureChartSpanStatement
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_23.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsChartIntegralStatement
import Definitions.hex_f8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeExistsUniquePointStatement
import Definitions.hex_44.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonemptyStatement
import Definitions.hex_10.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtChartLocalizationStatement
import Definitions.hex_a5.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralOverLocalizationScaledStatement
import Definitions.hex_4a.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMaxStatement
import Definitions.hex_96.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocalStatement
import Definitions.hex_b2.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeMemIffNotUnitLocalizationStatement
import Definitions.hex_b3.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionsTwoComponentsStatement
import Definitions.hex_dd.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingIntegralFractionStatement
import Definitions.hex_33.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartRingIntegralClosureFiniteStatement
import Definitions.hex_cc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompatStatement
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisation
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_T_integral_over_localization_scaled


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.NormEx
namespace GlobalTheory.CompanionTheory.Ar.NormEx
theorem _root_.solution {o K : Type} [CommRing o] [Field K] [Algebra o K] (A : Subalgebra o K) (R : Subring K)
    (hAR : ∀ a ∈ A, a ∈ R) (hR : ∀ r ∈ R, ∃ u ∈ A, ∃ v ∈ A, v ≠ 0 ∧ v⁻¹ ∈ R ∧ r = u / v)
    (P₁ P₂ : Ideal (integralClosure R K).toSubring)
    (hag : ∀ t : (integralClosure R K).toSubring, IsIntegral A (t : K) → (t ∈ P₁ ↔ t ∈ P₂)) : P₁ = P₂ := by
  have hRT : ∀ r ∈ R, r ∈ (integralClosure R K).toSubring := fun r hr =>
    isIntegral_algebraMap (x := (⟨r, hr⟩ : R))
  have key : ∀ Q₁ Q₂ : Ideal (integralClosure R K).toSubring,
      (∀ t : (integralClosure R K).toSubring, IsIntegral A (t : K) → t ∈ Q₁ → t ∈ Q₂) → Q₁ ≤ Q₂ := by
    intro Q₁ Q₂ h t ht
    obtain ⟨v, hv, hv0, hvi, hi⟩ := GlobalTheory.T.integral_over_localization_scaled A R hAR hR t t.2
    have h1 := h (⟨v, hRT v (hAR v hv)⟩ * t) hi (Q₁.mul_mem_left _ ht)
    have h2 := Q₂.mul_mem_left ⟨v⁻¹, hRT _ hvi⟩ h1
    have e : (⟨v⁻¹, hRT _ hvi⟩ : (integralClosure R K).toSubring) * (⟨v, hRT v (hAR v hv)⟩ * t) = t := by
      apply Subtype.ext
      change v⁻¹ * (v * (t : K)) = t
      field_simp
    rwa [e] at h2
  exact le_antisymm (key _ _ fun t ht => (hag t ht).1) (key _ _ fun t ht => (hag t ht).2)
end GlobalTheory.CompanionTheory.Ar.NormEx
