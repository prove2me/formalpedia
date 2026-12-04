-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.inStrictNormalCrossingPositionAt_strictTransform_of_mem_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:51.874258+00:00
-- url     : https://prove2.me/submissions/e82d0a16-22a2-447d-9dfd-5390c1a35cd0

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_11.hex_3c.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_exceptionalIdeal
import Theorems.hex_f0.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_coordIdeal
import Theorems.hex_f5.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_of_eq_top
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_9d.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_79.hex_f1.Thm_P2M_FunctorialResolution_EmbeddedResolution_quasiCompact_strictTransform__of_noetherianSpace_1b784c261706
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem length_strictTransform_append_exceptionalIdeal {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (E.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length = E.length + 1 := by
  simp
private theorem getElem_strictTransform_append_exceptionalIdeal_of_lt {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (i : ℕ) (hi : i < E.length)
    {h : i < (E.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length} :
    (E.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z])[i]'h
      = Blowup.strictTransform π Z (E[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi)]
  simp
private theorem getElem_length_strictTransform_append_exceptionalIdeal {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData)
    {h : E.length < (E.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length} :
    (E.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z])[E.length]'h
      = Blowup.exceptionalIdeal π Z := by
  rw [List.getElem_append_right (by simp)]
  simp
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    (hZE : HasStrictNormalCrossingsWith p Z E) (x₁ : X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    InStrictNormalCrossingPositionAt (π ≫ p) (E.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]) x₁ := by
  classical
  have instQuasiCompact : ∀ D : X.IdealSheafData, QuasiCompact (strictTransformι π Z D) :=
    fun D => quasiCompact_strictTransformι_of_noetherianSpace π Z D
  unfold HasStrictNormalCrossingsWith at hZE
  obtain ⟨U, hxU, m, c, a, S, ha1, ha2, ha3, hZU⟩ := hZE _ hx₁
  have hxmem : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hs, hx₁B⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c S hπ hZU x₁ hxmem
  set B := blowupChartOfIsBlowup π c S hπ hZU s hs with hBdef
  have hlen : (E.map (Blowup.strictTransform π Z) ++ [Blowup.exceptionalIdeal π Z]).length = E.length + 1 :=
    length_strictTransform_append_exceptionalIdeal π Z E
  unfold InStrictNormalCrossingPositionAt
  refine ⟨B.domain, hx₁B, m, B.chart,
    fun i => if i = E.length then some s else if a i = some s then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htj
    have hti' : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have htj' : (if j = E.length then some s else if a j = some s then none else a j) = some t :=
      htj
    rw [hlen] at hi hj
    by_cases hiE : i = E.length
    · by_cases hjE : j = E.length
      · rw [hiE, hjE]
      · exfalso
        rw [if_pos hiE] at hti'
        rw [if_neg hjE] at htj'
        have hts : s = t := Option.some.inj hti'
        by_cases haj : a j = some s
        · rw [if_pos haj] at htj'
          simp at htj'
        · rw [if_neg haj] at htj'
          exact haj (by rw [htj', ← hts])
    · by_cases hjE : j = E.length
      · exfalso
        rw [if_pos hjE] at htj'
        rw [if_neg hiE] at hti'
        have hts : s = t := Option.some.inj htj'
        by_cases hai : a i = some s
        · rw [if_pos hai] at hti'
          simp at hti'
        · rw [if_neg hai] at hti'
          exact hai (by rw [hti', ← hts])
      · rw [if_neg hiE] at hti'
        rw [if_neg hjE] at htj'
        by_cases hai : a i = some s
        · rw [if_pos hai] at hti'
          simp at hti'
        · rw [if_neg hai] at hti'
          by_cases haj : a j = some s
          · rw [if_pos haj] at htj'
            simp at htj'
          · rw [if_neg haj] at htj'
            exact ha1 i (by omega) j (by omega) t hti' htj'
  · intro i h hnone
    have hnone' : (if i = E.length then some s else if a i = some s then none else a i) = none :=
      hnone
    have hcount : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases hiE : i = E.length
    · rw [if_pos hiE] at hnone'
      simp at hnone'
    · have hi : i < E.length := by omega
      rw [getElem_strictTransform_append_exceptionalIdeal_of_lt π Z E i hi]
      rw [if_neg hiE] at hnone'
      by_cases hai : a i = some s
      · have hD := ha3 i hi s hai
        have hres := BlowupChart.restrictIdeal_strictTransform_coordIdeal B Z (E[i]'hi) hs hZU s hD
        simpa using hres
      · rw [if_neg hai] at hnone'
        exact BlowupChart.restrictIdeal_strictTransform_of_eq_top B Z (E[i]'hi) (ha2 i hi hnone')
  · intro i h t hti
    have hti' : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have hcount : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases hiE : i = E.length
    · subst hiE
      rw [getElem_length_strictTransform_append_exceptionalIdeal π Z E]
      have hts : s = t := by simpa using hti'
      rw [← hts]
      exact BlowupChart.restrictIdeal_exceptionalIdeal B Z hs hZU
    · have hi : i < E.length := by omega
      rw [getElem_strictTransform_append_exceptionalIdeal_of_lt π Z E i hi]
      rw [if_neg hiE] at hti'
      by_cases hai : a i = some s
      · rw [if_pos hai] at hti'
        simp at hti'
      · rw [if_neg hai] at hti'
        have hD := ha3 i hi t hti'
        have hts : t ≠ s := by
          intro hh
          exact hai (by rw [hti', hh])
        rw [BlowupChart.restrictIdeal_strictTransform_coordIdeal B Z (E[i]'hi) hs hZU t hD,
          if_neg hts]
end FunctorialResolution.EmbeddedResolution
