-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.comap_eq_strictTransform_mul_exceptionalIdeal_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:36:38.851668+00:00
-- url     : https://prove2.me/submissions/e13a13cf-6f9c-4519-b098-43c121685367

import Mathlib
import Definitions.hex_a0.hex_79.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_CartierDivisorComponents
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_e4.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_MaximalContactCover
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_df.hex_2d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_TotalTransform
import Theorems.hex_ea.hex_67.Thm_FunctorialResolution_EmbeddedResolution_exists_opens_totalTransform_eq_of_notMem_support
import Theorems.hex_6a.hex_20.Thm_FunctorialResolution_EmbeddedResolution_inter_support_subset_support_of_mem_coordIdeal
import Theorems.hex_34.hex_e2.Thm_FunctorialResolution_EmbeddedResolution_not_inter_support_subset_support_of_notMem_coordIdeal
import Theorems.hex_31.hex_7b.Thm_AlgebraicGeometry_Scheme_exists_affineOpens_mem_le
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_d8.hex_7e.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_comap_coordIdeal_of_mem
import Theorems.hex_aa.hex_40.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_comap_coordIdeal_of_not_mem
import Theorems.hex_56.hex_08.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_comap_coordIdeal_self
import Theorems.hex_dd.hex_44.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_comap_top
import Theorems.hex_11.hex_3c.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_exceptionalIdeal
import Theorems.hex_3b.hex_65.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_coordIdeal_of_notMem
import Theorems.hex_85.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_coordIdeal_self
import Theorems.hex_f5.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_of_eq_top
import Theorems.hex_8a.hex_c1.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_of_mem_of_ne
import Theorems.hex_f9.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_exists_etaleChart
import Theorems.hex_74.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_InStrictNormalCrossingPositionAt_exists_etaleChart
import Theorems.hex_d4.hex_8d.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_IsAdmissible_isNoetherian
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_d1.hex_d7.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart
import Theorems.hex_9d.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf
import Theorems.hex_f3.hex_39.Thm_FunctorialResolution_EmbeddedResolution_notMem_support_of_restrictIdeal_eq_top
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution : ∀ (T : MarkedIdealWithBoundary.{u}), T.IsAdmissible →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
      HasStrictNormalCrossingsWith T.structMap Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), Blowup.IsBlowupAlongIdealSheaf π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (Blowup.strictTransform π Z D).comap U'.ι * ((Blowup.exceptionalIdeal π Z).comap U'.ι) ^ ε := by
  intro T hV Z _hZsm hsnc X' π hπ D hD x'
  have : AlgebraicGeometry.IsNoetherian T.scheme := hV.isNoetherian
  have : NoetherianSpace ↥T.scheme := inferInstance
  have : AlgebraicGeometry.IsNoetherian X' := isNoetherian_of_isBlowupAlongIdealSheaf hπ
  have : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  by_cases hx : π x' ∈ Z.support
  · obtain ⟨U, hxU, m, c, a, S, _hinj, hnone, hsome, hZU⟩ := hsnc.exists_etaleChart hx
    obtain ⟨i, hi, hDi⟩ := List.mem_iff_getElem.mp hD
    have hx'U : x' ∈ π ⁻¹ᵁ U := hxU
    obtain ⟨s, hs, B, hx'B⟩ :
        ∃ (s : Fin m) (_ : s ∈ S) (B : BlowupChart π c S s), x' ∈ B.domain := by
      obtain ⟨s, hs, hmem⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c S hπ hZU x' hx'U
      exact ⟨s, hs, _, hmem⟩
    cases hai : a i with
    | none =>
      have hDtop : restrictIdeal D U = ⊤ := by
        have h1 := hnone i hi hai
        rwa [hDi] at h1
      refine ⟨B.domain, 0, hx'B, Or.inl rfl, ?_, ?_⟩
      · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
        obtain ⟨V, hxV, hsubV⟩ := hV'
        exact absurd (hsubV ⟨hx, hxV⟩)
          (notMem_support_of_restrictIdeal_eq_top D U _ hxU hDtop)
      · show restrictIdeal (D.comap π) B.domain =
          restrictIdeal (Blowup.strictTransform π Z D) B.domain *
            restrictIdeal (Blowup.exceptionalIdeal π Z) B.domain ^ 0
        rw [B.restrictIdeal_comap_top D hDtop, B.restrictIdeal_strictTransform_of_eq_top Z D hDtop,
          pow_zero, mul_one]
    | some t =>
      have hDU : restrictIdeal D U = c.coordIdeal {t} := by
        have h1 := hsome i hi t hai
        rwa [hDi] at h1
      by_cases htS : t ∈ S
      · have hcrit : ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
              (↑D.support : Set ↥T.scheme) :=
          ⟨U, hxU,
            inter_support_subset_support_of_mem_coordIdeal T.structMap c Z D S t htS hZU hDU⟩
        refine ⟨B.domain, 1, hx'B, Or.inr rfl, ⟨fun _ => hcrit, fun _ => rfl⟩, ?_⟩
        show restrictIdeal (D.comap π) B.domain =
          restrictIdeal (Blowup.strictTransform π Z D) B.domain *
            restrictIdeal (Blowup.exceptionalIdeal π Z) B.domain ^ 1
        by_cases hts : t = s
        · rw [hts] at hDU
          rw [B.restrictIdeal_comap_coordIdeal_self D hDU,
            B.restrictIdeal_strictTransform_coordIdeal_self Z D hs hZU hDU,
            B.restrictIdeal_exceptionalIdeal Z hs hZU, pow_one,
            Scheme.IdealSheafData.top_mul]
        · rw [B.restrictIdeal_comap_coordIdeal_of_mem D t htS hts hDU,
            B.restrictIdeal_strictTransform_of_mem_of_ne Z D hs hZU t htS hts hDU,
            B.restrictIdeal_exceptionalIdeal Z hs hZU, pow_one]
      · refine ⟨B.domain, 0, hx'B, Or.inl rfl, ?_, ?_⟩
        · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
          exfalso
          obtain ⟨V, hxV, hsubV⟩ := hV'
          obtain ⟨W, hxW, hWle⟩ :
              ∃ W : T.scheme.affineOpens, π x' ∈ W.1 ∧ W.1 ≤ U ⊓ V := by
            apply Scheme.exists_affineOpens_mem_le
            exact (⟨hxU, hxV⟩ : π x' ∈ U ⊓ V)
          have hWU : W.1 ≤ U := hWle.trans inf_le_left
          have hWV : W.1 ≤ V := hWle.trans inf_le_right
          have hZW := restrictIdeal_eq_restrict_coordIdeal_of_le hWU c Z S hZU
          have hDW := restrictIdeal_eq_restrict_coordIdeal_of_le hWU c D {t} hDU
          refine not_inter_support_subset_support_of_notMem_coordIdeal T.structMap W.2
            (c.restrict hWU) Z D S t htS hZW hDW (π x') hxW hx ?_
          intro w hw
          exact hsubV ⟨hw.1, SetLike.coe_subset_coe.mpr hWV hw.2⟩
        · show restrictIdeal (D.comap π) B.domain =
            restrictIdeal (Blowup.strictTransform π Z D) B.domain *
              restrictIdeal (Blowup.exceptionalIdeal π Z) B.domain ^ 0
          rw [B.restrictIdeal_comap_coordIdeal_of_not_mem D t htS hDU,
            B.restrictIdeal_strictTransform_coordIdeal_of_notMem Z D hs hZU t htS hDU, pow_zero, mul_one]
  · obtain ⟨V, hxV, hVeq⟩ := exists_opens_totalTransform_eq_of_notMem_support π Z D x' hx
    refine ⟨V, 1, hxV, Or.inr rfl, ?_, hVeq⟩
    refine ⟨fun _ => ⟨Z.support.compl, hx, ?_⟩, fun _ => rfl⟩
    intro y hy
    exact absurd hy.1 hy.2
end FunctorialResolution.EmbeddedResolution
