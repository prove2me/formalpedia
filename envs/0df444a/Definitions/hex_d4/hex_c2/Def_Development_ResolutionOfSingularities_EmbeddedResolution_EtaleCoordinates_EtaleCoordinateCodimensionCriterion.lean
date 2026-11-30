-- Prove2me | Definitions.hex_d4.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinateCodimensionCriterion
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinateCodimensionCriterion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:53:54.596277+00:00
-- url     : https://prove2.me/theorems/d4c27f72-7bd2-57be-9b78-4c1b1ee8804c
-- title:
--   Etale Coordinate Codimension Criterion
-- statement:
--   Definitions and structural lemmas for Etale Coordinate Codimension Criterion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/EtaleCoordinates/EtaleCoordinateCodimensionCriterion.lean

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_f6.hex_66.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ConstantCodimension
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_36.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsSmoothBaseChange
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d7.hex_76.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineSpaceSmooth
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
namespace FunctorialResolution.EmbeddedResolution
def castAddImage (c d : ℕ) : Finset (Fin (c + d)) :=
  (Finset.univ : Finset (Fin c)).image (Fin.castAdd d)
def etaleChartTop (k : Type u) [Field k] (c : ℕ) :
    EtaleChart (affineSpaceFinToSpec k c) (⊤ : (affineSpaceFin k c).Opens) c where
  map := (⊤ : (affineSpaceFin k c).Opens).ι
  comp_struct := rfl
  isEtale := inferInstance
end FunctorialResolution.EmbeddedResolution
end


