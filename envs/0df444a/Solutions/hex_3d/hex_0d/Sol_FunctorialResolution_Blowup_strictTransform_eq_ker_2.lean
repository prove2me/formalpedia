-- Prove2me | solution 2 for FunctorialResolution.Blowup.strictTransform_eq_ker
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:15:43.164423+00:00
-- url     : https://prove2.me/submissions/20a3cf31-7b21-4270-b5cd-2c0c5903c299

import Mathlib
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open FunctorialResolution FunctorialResolution.Blowup
noncomputable section
theorem solution {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    strictTransform f Z J = (strictTransformImmersion f Z J).ker := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
