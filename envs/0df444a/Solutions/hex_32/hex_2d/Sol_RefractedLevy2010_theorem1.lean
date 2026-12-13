-- Prove2me | solution 1 for RefractedLevy2010.theorem1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:01:10.650952+00:00
-- url     : https://prove2.me/submissions/698925e7-efc1-4bdf-943e-89691752b818

import Theorems.hex_72.hex_d1.Thm_RefractedLevy2010_Bridges_bvRefractionExistence
import Theorems.hex_e5.hex_77.Thm_RefractedLevy2010_Bridges_refractionExistenceGaussian
import Theorems.hex_51.hex_73.Thm_RefractedLevy2010_Bridges_refractionExistencePureJump
import Theorems.hex_37.hex_4c.Thm_RefractedLevy2010_Bridges_pathwiseUniqueness
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω := by
  by_cases hBV : X.BoundedVariation
  · exact RefractedLevy2010.Bridges.bvRefractionExistence X hcomplete δ b x hδ hBV
  · have hex : ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U := by
      rcases X.σ_nonneg.eq_or_lt with h | h
      · exact RefractedLevy2010.Bridges.refractionExistencePureJump X hcomplete δ hδ h.symm hBV b x
      · exact RefractedLevy2010.Bridges.refractionExistenceGaussian X hcomplete δ hδ h b x
    obtain ⟨U,hU⟩ := hex
    exact ⟨U,hU,fun V hV =>
      RefractedLevy2010.Bridges.pathwiseUniqueness X δ hδ.1.le b x U V hU hV⟩
