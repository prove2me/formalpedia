-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.comapIsoInvariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:20:43.50065+00:00
-- url     : https://prove2.me/submissions/f79b80d6-e05e-403d-9098-4315eb3602b5

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Theorems.hex_c1.hex_64.Thm_FunctorialResolution_EmbeddedResolution_orderAtLeastLocus_comap_iso_hom_eq_preimage
import Theorems.hex_93.hex_af.Thm_FunctorialResolution_EmbeddedResolution_strictTransform_comp_iso_hom
import Theorems.hex_95.hex_d9.Thm_FunctorialResolution_EmbeddedResolution_smooth_comap_iso
import Theorems.hex_69.hex_81.Thm_FunctorialResolution_EmbeddedResolution_hasStrictNormalCrossingsWith_comap_iso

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
theorem _root_.solution : ComapIsoInvariance.{u} where
  coSupport_comap := fun e J n => orderAtLeastLocus_comap_iso_hom_eq_preimage e J n
  hasSNCWith_comap := fun q e Z F h => hasStrictNormalCrossingsWith_comap_iso q e Z F h
  smooth_comap := fun q e Z h => smooth_comap_iso q e Z h
  strictTransform_comap := fun π e Z D => strictTransform_comp_iso_hom π e Z D
end FunctorialResolution.EmbeddedResolution
