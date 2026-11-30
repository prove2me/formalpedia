-- Prove2me | solution 1 for GlobalTheory.T.integral_closure_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:21:48.896806+00:00
-- url     : https://prove2.me/submissions/2dc00fbd-85db-49b3-837b-06d75efaf1f8

import Mathlib
import Definitions.hex_e3.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureFinite
import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_80.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureFiniteStatement
import Theorems.hex_1f.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_finite_integralClosure_of_essFiniteType_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra.EssFiniteType ℤ A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra A L] [IsScalarTower A K L], Module.Finite A (integralClosure A L) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.finite_integralClosure_of_essFiniteType_int | exact GlobalTheory.CompanionTheory.Ar.finite_integralClosure_of_essFiniteType_int | (intros; apply GlobalTheory.CompanionTheory.Ar.finite_integralClosure_of_essFiniteType_int <;> assumption)
end _root_.GlobalTheory.T
