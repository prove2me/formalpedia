-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.inStrictNormalCrossingPosition_singleton_of_isSmoothDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:47:16.777048+00:00
-- url     : https://prove2.me/submissions/ee8408a2-e867-4cc6-bb8d-8593d12c4491

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_6c.hex_35.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothDivisorEtaleChart
import Theorems.hex_f2.hex_8e.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_restrictIdeal_eq_coordIdeal_singleton
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_91.hex_0f.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_coordBasis_apply
import Theorems.hex_b2.hex_62.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_inducedBasis_apply
import Theorems.hex_d7.hex_09.Thm_FunctorialResolution_EmbeddedResolution_JacobianCriterion_tensorKaehlerBasis_mapBaseChange
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_08.hex_88.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_le
import Theorems.hex_e8.hex_24.Thm_FunctorialResolution_EmbeddedResolution_inStrictNormalCrossingPosition_iff
import Theorems.hex_c6.hex_e7.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_comap___a4ce28546e44
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.coordBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.inducedBasis_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.JacobianCriterion.tensorKaehlerBasis_mapBaseChange
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal



set_option autoImplicit false
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (D : X.IdealSheafData) (hD : IsSmoothDivisor p D) :
    InStrictNormalCrossingPosition p [D] := by
  rw [inStrictNormalCrossingPosition_iff]
  refine ⟨?_, fun x => ?_⟩
  · intro D' hD'
    simp only [List.mem_singleton] at hD'
    subst hD'
    exact hD
  · by_cases hx : x ∈ D.support
    · obtain ⟨U, m, c, j, hxU, hDU⟩ :=
        exists_etaleChart_restrictIdeal_eq_coordIdeal_singleton p D hD x hx
      refine ⟨U, hxU, m, c, fun _ => some j, ?_, ?_, ?_⟩
      · intro i hi i' hi' t _ _
        simp only [List.length_singleton] at hi hi'
        omega
      · intro i hi hnone
        simp at hnone
      · intro i hi t ht
        have htj : t = j := (Option.some.inj ht).symm
        subst htj
        have hi0 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst hi0
        simpa using hDU
    · obtain ⟨U, m, hxU, hUW, hUaff, hc⟩ :=
        exists_etaleChart_le p x
          (⟨((D.support : Set X))ᶜ, D.support.2.isOpen_compl⟩ : X.Opens) hx
      obtain ⟨c⟩ := hc
      have hbot : (D.comap U.ι).support = ⊥ := by
        rw [Scheme.IdealSheafData.support_comap]
        refine le_antisymm ?_ bot_le
        intro y hy
        have h1 : U.ι.base y ∈ D.support := hy
        have h2 : U.ι.base y ∈ (U : Set ↥X) := by
          rw [← Scheme.Opens.range_ι U]
          exact Set.mem_range_self y
        exact absurd h1 (hUW h2)
      have htop : restrictIdeal D U = ⊤ := by
        rw [restrictIdeal_eq_comap_ι]
        exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hbot
      refine ⟨U, hxU, m, c, fun _ => none, ?_, ?_, ?_⟩
      · intro i hi i' hi' t ht _
        simp at ht
      · intro i hi _
        have hi0 : i = 0 := by
          simp only [List.length_singleton] at hi
          omega
        subst hi0
        simpa using htop
      · intro i hi t ht
        simp at ht
end FunctorialResolution.EmbeddedResolution
