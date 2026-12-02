-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.reg_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:29:52.71068+00:00
-- url     : https://prove2.me/submissions/03b4a78d-82ff-44de-a68b-ad9e7038469a

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOnNhdOfDifferentiableOn
import Definitions.hex_03.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariables
import Definitions.hex_50.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SheetCoverOfArithmeticVariety
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ram_sheet_null
import Theorems.hex_66.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_vanishing_sheet_measure_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (P : Ideal (MRing J)) (n : ℕ) (Ψ : (((k : K) → J k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (V : Set (Fin n → ℂ)) (γ : (Fin n → ℂ) → (Σ k, J k) → ℂ), IsArithVar P (n + 1) → IsGoodProj P Ψ → IsOpen V → DifferentiableOn ℂ γ V → (∀ t ∈ V, γ t ∈ mcPts P) → (∀ t ∈ V, ∀ t' ∈ V, γ t ∈ torusSat {γ t'} → t = t') → volume (V \ sheetReg Ψ γ V) = 0 := by
  intro K _ J _ P n Ψ V γ hP hΨ hV hol hmem hinj
  refine measure_mono_null ?_ (measure_union_null (vanishing_sheet_measure_zero K J P n Ψ V γ hP hΨ hV hol hmem hinj)
    (ram_sheet_null K J P n Ψ V γ hP hΨ hV hol hmem hinj))
  rintro t ⟨htV, ht⟩
  by_cases h0 : Ψ (segre (γ t)) 0 = 0
  · exact Or.inl ⟨htV, h0⟩
  · refine Or.inr ⟨htV, h0, ?_⟩
    by_contra hd
    exact ht ⟨htV, h0, hd⟩
end GlobalTheory.CompanionTheory.Ar.Cusp
