-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.eq_of_isBlowupAlongIdealSheaf_of_notMem_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:33:45.883415+00:00
-- url     : https://prove2.me/submissions/ffbb97da-13ec-4d1d-8633-d60e5ccf01a1

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_0b.hex_87.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupIsoOffCenter
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_77.hex_93.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialGeometryHypotheses
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_35.hex_47.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SupportsAlongSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_2c.hex_77.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_StrictTransformComponents
import Theorems.hex_9e.hex_b3.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_isIso_of_top
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_4c.hex_38.Thm_P2M_FunctorialResolution_Blowup_comap___support_compl_eq_top_7d133a646fc9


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
theorem _root_.solution {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : Blowup.IsBlowupAlongIdealSheaf π Z) (x y : ↥X')
    (hx : π x ∉ Z.support) (hy : π y ∉ Z.support) (hxy : π x = π y) : x = y := by
  have h1 := h.restrict Z.support.compl
  rw [Blowup.comap_ι_support_compl_eq_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.isIso_of_top
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hx' : x ∈ (π ⁻¹ᵁ Z.support.compl) := hx
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  have key : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := by
    apply Subtype.ext
    rw [he ⟨x, hx'⟩, he ⟨y, hy'⟩]
    exact hxy
  exact congrArg Subtype.val (e.injective key)
end FunctorialResolution.EmbeddedResolution
