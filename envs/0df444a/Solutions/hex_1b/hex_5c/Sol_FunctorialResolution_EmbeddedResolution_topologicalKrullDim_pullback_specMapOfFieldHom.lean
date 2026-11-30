-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.topologicalKrullDim_pullback_specMapOfFieldHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:11:33.726307+00:00
-- url     : https://prove2.me/submissions/e028fc88-63e7-4fee-af2c-94d698bdb18a

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_bf.hex_65.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartFieldBaseChange
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_89.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StalkKrullDimension
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_50.hex_72.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FiniteKrullDim
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_ce.hex_c1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_KrullDimEtaleBaseChange
import Theorems.hex_4a.hex_d2.Thm_FunctorialResolution_EmbeddedResolution_ringKrullDim_stalk_le_of_etaleChart_of_isLocallyNoetherian
import Theorems.hex_3b.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_etaleChart_dim_le_topologicalKrullDim
import Theorems.hex_f9.hex_3e.Thm_FunctorialResolution_EmbeddedResolution_HasStrictNormalCrossingsWith_exists_etaleChart
import Theorems.hex_74.hex_ae.Thm_FunctorialResolution_EmbeddedResolution_InStrictNormalCrossingPositionAt_exists_etaleChart
import Theorems.hex_d8.hex_09.Thm_FunctorialResolution_EmbeddedResolution_algebraMap_sectionsAlgebra
import Theorems.hex_d1.hex_d7.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart
import Theorems.hex_19.hex_c8.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_pullback_specMap
import Theorems.hex_f3.hex_ed.Thm_FunctorialResolution_EmbeddedResolution_isPullback_pullback_specMap
import Theorems.hex_cc.hex_05.Thm_FunctorialResolution_EmbeddedResolution_topologicalKrullDim_le_of_forall_ringKrullDim_stalk_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace FunctorialResolution.EmbeddedResolution
private theorem isLocallyNoetherian_of_smooth_over_field {k : Type u} [Field k]
    {P : Scheme.{u}} (pP : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth pP] :
    AlgebraicGeometry.IsLocallyNoetherian P := by
  refine ⟨fun U => ?_⟩
  exact @isNoetherianRing_sections k _ _ P pP _ U (sectionsAlgebra k pP U.1)
    (algebraMap_sectionsAlgebra k pP U.1)
private theorem surjective_base_pullback_fst_specMapOfFieldHom {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (f : k →+* K) :
    Function.Surjective (pullback.fst p (specMapOfFieldHom k K f)).base := by
  have hsq := isPullback_pullback_specMap p (CommRingCat.ofHom f)
  have hS : AlgebraicGeometry.Surjective (specMapOfFieldHom k K f) :=
    FunctorialResolution.EmbeddedResolution.instSurjectiveSpecMapOfFieldHom k K f
  have : AlgebraicGeometry.Surjective (pullback.fst p (specMapOfFieldHom k K f)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Surjective) hsq hS
  exact Scheme.Hom.surjective _
private theorem topologicalKrullDim_pullback_spec_map_of_surjective {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (hsurj : Function.Surjective (pullback.fst p (Spec.map φ)).base) :
    topologicalKrullDim ↥(pullback p (Spec.map φ)) = topologicalKrullDim ↥X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    isLocallyNoetherian_of_smooth_over_field p
  have : AlgebraicGeometry.IsLocallyNoetherian (pullback p (Spec.map φ)) :=
    isLocallyNoetherian_of_smooth_over_field (pullback.snd p (Spec.map φ))
  refine le_antisymm ?_ ?_
  · refine topologicalKrullDim_le_of_forall_ringKrullDim_stalk_le _ _ ?_
    intro y
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_etaleChart p ((pullback.fst p (Spec.map φ)).base y)
    obtain ⟨V, -, c', -, hyV, -⟩ := exists_etaleChart_pullback_specMap p φ c y hxU
    exact le_trans
      (ringKrullDim_stalk_le_of_etaleChart_of_isLocallyNoetherian (pullback.snd p (Spec.map φ)) c' y hyV)
      (etaleChart_dim_le_topologicalKrullDim p c hU
        ⟨(pullback.fst p (Spec.map φ)).base y, hxU⟩)
  · refine topologicalKrullDim_le_of_forall_ringKrullDim_stalk_le _ _ ?_
    intro x
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_etaleChart p x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨V, -, c', hVaff, hyV, -⟩ := exists_etaleChart_pullback_specMap p φ c y hxU
    exact le_trans (ringKrullDim_stalk_le_of_etaleChart_of_isLocallyNoetherian p c _ hxU)
      (etaleChart_dim_le_topologicalKrullDim (pullback.snd p (Spec.map φ)) c' hVaff ⟨y, hyV⟩)
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (f : k →+* K) :
    topologicalKrullDim ↥(pullback p (specMapOfFieldHom k K f)) = topologicalKrullDim ↥X :=
  topologicalKrullDim_pullback_spec_map_of_surjective p (CommRingCat.ofHom f)
    (surjective_base_pullback_fst_specMapOfFieldHom p f)
end FunctorialResolution.EmbeddedResolution
