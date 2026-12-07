-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.indexBeforeMoveToFront_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:40.378591+00:00
-- url     : https://prove2.me/submissions/8514e97b-88f3-4fbd-bfc1-c22b6c406338

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_28.hex_dd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_StrictNormalCrossingsMoveToFront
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
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {α : Type*}
theorem solution (j i : ℕ) : indexBeforeMoveToFront j (i + 1) = if i < j then i else i + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
