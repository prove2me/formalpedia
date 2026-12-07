-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.support_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:23:46.5292+00:00
-- url     : https://prove2.me/submissions/01645a80-52fd-49d4-a8ee-c2c815123209

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_15.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SupportFlatPullback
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
theorem solution {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = (fun x : ↥X => f x) ⁻¹' (I.support : Set ↥Y) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
