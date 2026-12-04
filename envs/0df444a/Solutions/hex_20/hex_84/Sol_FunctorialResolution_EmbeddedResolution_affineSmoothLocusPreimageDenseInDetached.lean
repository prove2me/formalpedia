-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.affineSmoothLocusPreimageDenseInDetached
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:48.489775+00:00
-- url     : https://prove2.me/submissions/3507dc31-13dc-466a-bc92-0f3b67416870

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_81.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineResolutionConditions
import Definitions.hex_5f.hex_cf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedComponents
import Definitions.hex_a9.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GenericPointsAvoidCenter
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_34.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SmoothLocusPreimageDense
import Theorems.hex_26.hex_f1.Thm_FunctorialResolution_EmbeddedResolution_dense_of_forall_mem_of_isGenericPoint
import Theorems.hex_4e.hex_63.Thm_FunctorialResolution_EmbeddedResolution_mem_of_isGenericPoint_of_isOpen_of_dense
import Theorems.hex_f3.hex_4b.Thm_FunctorialResolution_EmbeddedResolution_exists_isGenericPoint_image_of_isClosedEmbedding
import Theorems.hex_7a.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_exists_isGenericPoint_image_of_isOpenEmbedding
import Theorems.hex_09.hex_63.Thm_FunctorialResolution_EmbeddedResolution_isOpenImmersion_strictTransformZeroToBase
import Theorems.hex_b2.hex_98.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_detachedToBase_def
import Theorems.hex_cc.hex_ea.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_exists_irreducibleComponent_isGenericPoint_strictTransformMap
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_05.hex_e0.Thm_FunctorialResolution_EmbeddedResolution_discardedComponents_subset_irreducibleComponents
import Theorems.hex_3b.hex_03.Thm_FunctorialResolution_EmbeddedResolution_isNoetherian_ambientLevel
import Theorems.hex_c1.hex_42.Thm_P2M_FunctorialResolution_EmbeddedResolution_isClosedEmbedding_discarded__3734af6d88bc
import Theorems.hex_96.hex_40.Thm_P2M_FunctorialResolution_EmbeddedResolution_range_discarded__eq_sUnion_discardedComponents_5a41a52f0d35

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem exists_isGenericPoint_strictTransformToZero {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {pY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType pY] [AlgebraicGeometry.IsReduced Y]
    (S : AffineSpacePrincipalizationData k Y pY)
    (hN : ∀ j ≤ S.ambientLength, AlgebraicGeometry.IsNoetherian (S.ambientLevel j)) (n : ℕ) :
    n ≤ S.ambientLength → ∀ (C : Set ↥(S.strictTransform n)),
      C ∈ irreducibleComponents ↥(S.strictTransform n) → ∀ η : ↥(S.strictTransform n),
      IsGenericPoint η C →
      ∃ D ∈ irreducibleComponents ↥(S.strictTransform 0),
        IsGenericPoint ((S.strictTransformToZero n).base η) D := by
  induction n with
  | zero =>
    intro _ C hC η hη
    exact ⟨C, hC, hη⟩
  | succ m ih =>
    intro hn C hC η hη
    have hm : m < S.ambientLength := hn
    obtain ⟨C', hC', hgen', -⟩ :=
      EmbeddedBlowupSequence.exists_irreducibleComponent_isGenericPoint_strictTransformMap S.toEmbeddedBlowupSequence (fun j hj => hN j hj) m hm C hC η hη
    obtain ⟨D, hD, hDgen⟩ := ih (le_of_lt hm) C' hC' ((S.strictTransformMap m).base η) hgen'
    exact ⟨D, hD, hDgen⟩
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (A : PrincipalizationAlgorithm.{u}) (hemb : AffineEmbedsIntoAffineSpace.{u})
    (hsnc : NilIsStrictNormalCrossingsOnAffineSpace.{u}) (hsm : AffineSpaceIsSmooth.{u}) :
    AffineSmoothLocusPreimageDenseInDetached A hemb hsnc hsm := by
  intro k _ _ Y pY _ _ _ _ i hi
  have hY : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_locallyOfFiniteType pY
  apply dense_of_forall_mem_of_isGenericPoint
  intro C hC η hη
  obtain ⟨Z, hZ, hZgen⟩ :=
    exists_isGenericPoint_image_of_isClosedEmbedding
      (isClosedEmbedding_discardedι A hemb hsnc hsm k Y pY i)
      (discardedComponents_subset_irreducibleComponents A hemb hsnc hsm k Y pY i)
      (range_discardedι_eq_sUnion_discardedComponents A hemb hsnc hsm k Y pY i hi).symm hC hη
  have hZc := discardedComponents_subset_irreducibleComponents A hemb hsnc hsm k Y pY i hZ
  obtain ⟨D, hD, hDgen⟩ :=
    exists_isGenericPoint_strictTransformToZero (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY)
      (fun j hj =>
        isNoetherian_ambientLevel (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY) j hj)
      i (le_of_lt hi) Z hZc _ hZgen
  have := isOpenImmersion_strictTransformZeroToBase (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY)
  obtain ⟨E, hE, hEgen⟩ :=
    exists_isGenericPoint_image_of_isOpenEmbedding
      (Scheme.Hom.isOpenEmbedding
        (AffineSpacePrincipalizationData.ofAffine A hemb hsnc hsm k Y pY).strictTransformZeroToBase)
      hD hDgen
  have hdense : Dense ((pY.smoothLocus : Set ↥Y)) := pY.dense_smoothLocus_of_perfectField
  have hmem := mem_of_isGenericPoint_of_isOpen_of_dense
    (U := (pY.smoothLocus : Set ↥Y)) (pY.smoothLocus).isOpen hdense hE hEgen
  rw [Set.mem_preimage, AffineSpacePrincipalizationData.detachedToBase_def]
  exact hmem
end FunctorialResolution.EmbeddedResolution
