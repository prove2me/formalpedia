-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.isMonomialSplitting_comap_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:33:51.180695+00:00
-- url     : https://prove2.me/submissions/bdbfc7ae-b3df-49f4-b6cc-7c60c3b13439

import Mathlib
import Definitions.hex_8e.hex_7c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateSubstitution
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_2b.hex_33.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IrreducibleComponentsOfSupport
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_7c.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPartAlongDivisor
import Definitions.hex_16.hex_9c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialSplitting
import Definitions.hex_2b.hex_8b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialSplittingFlatPullback
import Theorems.hex_a9.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_isMonomialSplitting_comap_of_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
universe u
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {X Y : Scheme.{u}}
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (h : Y ⟶ X) [AlgebraicGeometry.Smooth h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : IsMonomialSplitting E I M N) :
    IsMonomialSplitting (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) := by
  have : AlgebraicGeometry.Flat h := inferInstance
  exact isMonomialSplitting_comap_of_flat h hs
end FunctorialResolution.EmbeddedResolution
