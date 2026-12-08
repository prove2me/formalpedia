-- Prove2me | solution 2 for GlobalTheory.WeierstrassCurve.over_eq_toSpec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:54.137527+00:00
-- url     : https://prove2.me/submissions/dae60ebd-9a8f-4c8b-94ed-a6112632d04f

import Mathlib
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal Limits
universe u
noncomputable section
open GlobalTheory
open GlobalTheory.WeierstrassCurve
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
theorem solution : scheme W ↘ Spec (.of R) = toSpec W := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
