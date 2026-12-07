-- Prove2me | Definitions.hex_90.hex_47.Def_Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing
-- name    : Development_ResolutionOfSingularities_HasSimpleNormalCrossingsOfInStrictNormalCrossing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T20:44:38.176196+00:00
-- url     : https://prove2.me/theorems/90471a56-adff-5727-93da-0dbacf99298a
-- title:
--   Has Simple Normal Crossings Of In Strict Normal Crossing
-- statement:
--   Definitions and structural lemmas for Has Simple Normal Crossings Of In Strict Normal Crossing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/HasSimpleNormalCrossingsOfInStrictNormalCrossing.lean

import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_c5.hex_11.Def_Development_ResolutionOfSingularities_EmbeddedResolution_HironakaTheorem
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_eb.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequenceBoundary
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_61.hex_d7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_PrincipalizationWithRadicalCenters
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
namespace FunctorialResolution
theorem inStrictNormalCrossingPosition_of_hasSimpleNormalCrossings {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} (h : HasSimpleNormalCrossings p E) :
    FunctorialResolution.EmbeddedResolution.InStrictNormalCrossingPosition p E := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨U, hx, m, c, hc, he, a, h1, h2, h3⟩ := h.2 x
  exact ⟨U, hx, m, ⟨c, hc, he⟩, a, h1, h2, h3⟩
noncomputable def blowupSequenceOfIdealBlowupSequence {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (M : FunctorialResolution.EmbeddedResolution.IdealBlowupSequence p I E) : BlowupSequence X :=
  ⟨M.length, M.tower, M.isoZero, M.center, M.isBlowup⟩
noncomputable def principalizationRuleOfAlgorithm (A : EmbeddedResolution.PrincipalizationAlgorithm.{u}) : PrincipalizationRuleCharZero.{u} :=
  fun k _ _ X p _ _ _ I hI E hE =>
    blowupSequenceOfIdealBlowupSequence (A k X p I hI E (inStrictNormalCrossingPosition_of_hasSimpleNormalCrossings hE))
end FunctorialResolution


