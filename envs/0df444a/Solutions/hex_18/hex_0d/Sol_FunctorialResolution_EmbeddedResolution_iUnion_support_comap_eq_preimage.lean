-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.iUnion_support_comap_eq_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:25.195671+00:00
-- url     : https://prove2.me/submissions/17037416-44fc-4a8e-87e9-470131521417

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_21.hex_38.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificateMonotone
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_74.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactResolution
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_fe.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_StrictPullbackBlowupSeq
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_b9.hex_62.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_OrderCertificate
import Theorems.hex_f0.hex_bd.Thm_AlgebraicGeometry_Scheme_IdealSheafData_mem_support_comap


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
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X Y : Scheme.{u}} (f : X ⟶ Y)
    (l : List Y.IdealSheafData) :
    (⋃ J ∈ l.map (fun D => D.comap f), (↑J.support : Set ↥X)) =
      (⇑f) ⁻¹' (⋃ J ∈ l, (↑J.support : Set ↥Y)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, hJ, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hJ
    exact Set.mem_preimage.2 (Set.mem_iUnion₂.2
      ⟨D, hD, (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap ..).mp hx⟩)
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx)
    exact Set.mem_iUnion₂.2
      ⟨D.comap f, List.mem_map.2 ⟨D, hD, rfl⟩,
        (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap ..).mpr hx⟩
end FunctorialResolution.EmbeddedResolution
