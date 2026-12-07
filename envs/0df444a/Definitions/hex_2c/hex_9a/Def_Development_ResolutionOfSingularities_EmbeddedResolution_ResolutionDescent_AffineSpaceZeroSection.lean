-- Prove2me | Definitions.hex_2c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceZeroSection
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceZeroSection
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:32:24.365569+00:00
-- url     : https://prove2.me/theorems/2c9ababb-db0d-5c5c-961c-157416015547
-- title:
--   Affine Space Zero Section
-- statement:
--   Definitions and structural lemmas for Affine Space Zero Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/AffineSpaceZeroSection.lean

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_37.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_AffineSpaceCoordinates
import Definitions.hex_22.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCoordinateCodimension
import Definitions.hex_b3.hex_e3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCoordinateCodimensionPullback
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_56.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceOrigin
import Definitions.hex_d6.hex_a8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceProduct
import Definitions.hex_37.hex_3b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceChartPresentation
import Definitions.hex_c0.hex_75.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineSpaceLinearEmbeddings
import Definitions.hex_3a.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_KernelFlatBaseChange
import Definitions.hex_4f.hex_e3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_IntersectionComponentsFlatBaseChange
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_c2.hex_2e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IrreducibleComponentsFlatPreimage
import Definitions.hex_15.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SupportFlatPullback
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_a0.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_trans
import Theorems.hex_6c.hex_02.Thm_FunctorialResolution_EmbeddedResolution_affineSpaceInl_comp_projLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.affineSpaceInl_comp_projLeft


set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
abbrev opensPreimageProjLeft (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).Opens) :
    (affineSpaceIndexedBy k (ULift.{u, 0} (Fin M ⊕ Fin p))).Opens :=
  (Opens.map (projLeft k M p).base).obj U
theorem range_affineSpaceInl_subset_range_opensPreimageProjLeft (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).Opens) :
    Set.range ⇑(U.ι ≫ affineSpaceInl k M p) ⊆ Set.range ⇑(opensPreimageProjLeft k M p U).ι := by
  have hcomp : (U.ι ≫ affineSpaceInl k M p) ≫ projLeft k M p = U.ι := by
    rw [Category.assoc, affineSpaceInl_comp_projLeft, Category.comp_id]
  rw [Set.range_subset_iff]
  intro x
  have hx : (projLeft k M p) ((U.ι ≫ affineSpaceInl k M p) x) = U.ι x :=
    congrArg (fun f : (U : Scheme.{u}) ⟶ affineSpaceIndexedBy k (ULift.{u, 0} (Fin M)) => ⇑f x) hcomp
  have hmem : (U.ι ≫ affineSpaceInl k M p) x ∈ opensPreimageProjLeft k M p U := by
    show (projLeft k M p) ((U.ι ≫ affineSpaceInl k M p) x) ∈ U
    rw [hx]
    exact x.2
  exact ⟨⟨(U.ι ≫ affineSpaceInl k M p) x, hmem⟩, rfl⟩
theorem exists_zeroSectionOverOpen (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).Opens) :
    ∃ z, z ≫ (opensPreimageProjLeft k M p U).ι = U.ι ≫ affineSpaceInl k M p ∧
      z ≫ (projLeft k M p ∣_ U) = 𝟙 _ := by
  have hfac : IsOpenImmersion.lift (opensPreimageProjLeft k M p U).ι (U.ι ≫ affineSpaceInl k M p)
        (range_affineSpaceInl_subset_range_opensPreimageProjLeft k M p U) ≫ (projLeft k M p ⁻¹ᵁ U).ι =
      U.ι ≫ affineSpaceInl k M p :=
    IsOpenImmersion.lift_fac (opensPreimageProjLeft k M p U).ι (U.ι ≫ affineSpaceInl k M p)
      (range_affineSpaceInl_subset_range_opensPreimageProjLeft k M p U)
  refine ⟨IsOpenImmersion.lift (opensPreimageProjLeft k M p U).ι (U.ι ≫ affineSpaceInl k M p)
      (range_affineSpaceInl_subset_range_opensPreimageProjLeft k M p U), hfac, ?_⟩
  rw [← cancel_mono (U.ι), Category.assoc, Category.id_comp, morphismRestrict_ι,
    ← Category.assoc, hfac, Category.assoc, affineSpaceInl_comp_projLeft, Category.comp_id]
def zeroSectionOverOpen (k : Type u) [Field k] (M p : ℕ)
    (U : (affineSpaceIndexedBy k (ULift.{u, 0} (Fin M))).Opens) :=
  (exists_zeroSectionOverOpen k M p U).choose
def uliftFinSumEquiv (c p : ℕ) : ULift.{u, 0} (Fin c ⊕ Fin p) ≃ ULift.{u, 0} (Fin (c + p)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)
namespace HasSmoothCoordCodim
end HasSmoothCoordCodim
end FunctorialResolution.EmbeddedResolution
end


