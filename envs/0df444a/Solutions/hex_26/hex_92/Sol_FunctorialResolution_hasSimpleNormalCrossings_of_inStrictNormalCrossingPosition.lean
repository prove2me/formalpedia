-- Prove2me | solution 1 for FunctorialResolution.hasSimpleNormalCrossings_of_inStrictNormalCrossingPosition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:46:18.351336+00:00
-- url     : https://prove2.me/submissions/8bc29e4d-9db9-4312-a551-6eab0a9a317a

import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_c5.hex_11.Def_Development_ResolutionOfSingularities_EmbeddedResolution_HironakaTheorem
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_eb.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequenceBoundary
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_61.hex_d7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_PrincipalizationWithRadicalCenters
import Definitions.hex_90.hex_47.Def_Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
open FunctorialResolution
namespace FunctorialResolution
theorem _root_.solution {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} (h : FunctorialResolution.EmbeddedResolution.InStrictNormalCrossingPosition p E) :
    HasSimpleNormalCrossings p E := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨U, hx, m, c, a, h1, h2, h3⟩ := h.2 x
  exact ⟨U, hx, m, c.map, c.comp_struct, c.isEtale, a, h1, h2, h3⟩
end FunctorialResolution
