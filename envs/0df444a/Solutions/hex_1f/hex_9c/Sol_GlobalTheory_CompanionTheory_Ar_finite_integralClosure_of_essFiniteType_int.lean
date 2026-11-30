-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.finite_integralClosure_of_essFiniteType_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:29:46.968439+00:00
-- url     : https://prove2.me/submissions/b49f2874-aa93-4385-ba1e-921108e30ee2

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_14.hex_7f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinClosure
import Definitions.hex_e3.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralClosureFinite
import Theorems.hex_94.hex_3c.Thm_PositivityTheory_HtPt_Mb_fin_closure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra.EssFiniteType ℤ A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra A L] [IsScalarTower A K L], Module.Finite A (integralClosure A L) :=
  @PositivityTheory.HtPt.Mb.fin_closure
end GlobalTheory.CompanionTheory.Ar
