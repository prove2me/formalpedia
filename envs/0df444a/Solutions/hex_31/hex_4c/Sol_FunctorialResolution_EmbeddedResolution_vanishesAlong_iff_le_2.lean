-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.vanishesAlong_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:43.715081+00:00
-- url     : https://prove2.me/submissions/a0d3709e-32ea-4f2a-88ed-b732a3a83de2

import Mathlib
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
theorem solution {X : Scheme.{u}} (I J : X.IdealSheafData) :
    VanishesAlong I J ↔ I ≤ J := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
