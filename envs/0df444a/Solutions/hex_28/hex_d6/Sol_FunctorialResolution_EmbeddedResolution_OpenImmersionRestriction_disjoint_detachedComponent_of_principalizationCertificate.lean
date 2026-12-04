-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction.disjoint_detachedComponent_of_principalizationCertificate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:52:24.268317+00:00
-- url     : https://prove2.me/submissions/1439bac7-b456-4fc6-914a-ba1b1a3cd6e9

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_6d.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_EmbeddedResolutionRule
import Definitions.hex_36.hex_60.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_GenericPointImage
import Definitions.hex_a0.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_RestrictionToOpens
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_ee.hex_f9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CanonicalPrincipalization
import Definitions.hex_5d.hex_0f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationConstruction
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_38.hex_d9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_AmbientEmbedding
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_75.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformIsolation_ChartIsolation
import Theorems.hex_5c.hex_c2.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_mem_detachedComponents
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_06.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_orderOneCentersIsolated_of_principalizationCertificate
import Theorems.hex_f9.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_isGenericPoint_image_of_isClosedEmbedding
import Theorems.hex_f5.hex_ef.Thm_FunctorialResolution_EmbeddedResolution_one_le_orderAt_iff_mem_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction
namespace FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction
theorem _root_.solution
    {V : VanishingAssignment.{u}} (hV : IdealSheafGeometryHypotheses V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
    (S : EmbeddedBlowupSequence k Y pY) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictTransform i)]
    (I : (S.schemeAt i).IdealSheafData) (Mem : Set ↥(S.schemeAt i))
    (hcl : Topology.IsClosedEmbedding ⇑(S.strictTransformι i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.strictTransform i),
      ∀ ξ : ↥(S.strictTransform i), IsGenericPoint ξ C → ((S.strictTransformι i).base ξ) ∉ Mem)
    (hagree : ∀ C ∈ irreducibleComponents ↥(S.strictTransform i),
      ∀ ξ : ↥(S.strictTransform i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.strictTransformι i).base '' C),
        AgreeNear I (V (S.schemeAt i) ⟨⇑(S.strictTransformι i).base '' C, hC⟩) ((S.strictTransformι i).base ξ) ∧
          orderAt I ((S.strictTransformι i).base ξ) = 1)
    (hcert : ∃ q : S.schemeAt i ⟶ Spec (CommRingCat.of k),
      PrincipalizationCertificate (S.schemeAt i) q I 1 Mem (S.ambientCenter i))
    {C₁ C₂ : Set ↥(S.strictTransform i)}
    (h₁ : C₁ ∈ S.detachedComponents i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.strictTransform i))
    (h₂' : C₂ ∉ S.detachedComponents i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := hcert
  have hiso := orderOneCentersIsolated_of_principalizationCertificate (V := V) hV hq
  have hC₁comp := ((S.mem_detachedComponents i C₁).1 h₁).1
  have hC₁sub := ((S.mem_detachedComponents i C₁).1 h₁).2
  have hcl₁ : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ hC₁comp
  have hcl₂ : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, hξ₁⟩ := QuasiSober.sober hC₁comp.1 hcl₁
  obtain ⟨ξ₂, hξ₂⟩ := QuasiSober.sober h₂.1 hcl₂
  have him1 : IsClosed (⇑(S.strictTransformι i).base '' C₁) := hcl.isClosedMap _ hcl₁
  have him2 : IsClosed (⇑(S.strictTransformι i).base '' C₂) := hcl.isClosedMap _ hcl₂
  have hirr1 : IsIrreducible (⇑(S.strictTransformι i).base '' C₁) :=
    hC₁comp.1.image _ hcl.continuous.continuousOn
  have hirr2 : IsIrreducible (⇑(S.strictTransformι i).base '' C₂) :=
    h₂.1.image _ hcl.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.strictTransformι i).base ξ₁) (⇑(S.strictTransformι i).base '' C₁) :=
    isGenericPoint_image_of_isClosedEmbedding hcl hξ₁
  have hg2 : IsGenericPoint ((S.strictTransformι i).base ξ₂) (⇑(S.strictTransformι i).base '' C₂) :=
    isGenericPoint_image_of_isClosedEmbedding hcl hξ₂
  obtain ⟨hag1, hord1⟩ := hagree C₁ hC₁comp ξ₁ hξ₁ him1
  obtain ⟨hag2, hord2⟩ := hagree C₂ h₂ ξ₂ hξ₂ him2
  have hnotcenter :
      ((S.strictTransformι i).base ξ₂) ∉ ((S.ambientCenter i).support : Set ↥(S.schemeAt i)) := by
    intro hmem2
    apply h₂'
    rw [S.mem_detachedComponents i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.schemeAt i) (S.ambientCenter i))).mp hmem2⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.strictTransformι i).base '' C₁, ⇑(S.strictTransformι i).base '' C₂,
      (S.strictTransformι i).base ξ₁, (S.strictTransformι i).base ξ₂, (S.strictTransformι i).base x,
      him1, him2, hirr1, hirr2, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl hC₁sub hnotcenter (hmem C₁ hC₁comp ξ₁ hξ₁) (hmem C₂ h₂ ξ₂ hξ₂) hag1 hord1
    ((one_le_orderAt_iff_mem_support I ((S.strictTransformι i).base ξ₂)).1 (le_of_eq hord2.symm))
end FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction
