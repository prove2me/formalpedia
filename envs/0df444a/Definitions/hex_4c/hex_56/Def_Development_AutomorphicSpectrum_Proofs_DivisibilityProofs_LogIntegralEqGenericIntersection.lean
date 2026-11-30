-- Prove2me | Definitions.hex_4c.hex_56.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralEqGenericIntersection
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralEqGenericIntersection
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:33:37.300598+00:00
-- url     : https://prove2.me/theorems/4c560f89-753e-5a08-a443-f2a97f321b16
-- title:
--   Log Integral Eq Generic Intersection
-- statement:
--   Definitions and structural lemmas for Log Integral Eq Generic Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/LogIntegralEqGenericIntersection.lean

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_af.hex_65.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralCongrSmul
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_8c.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FractionRingRingEquiv
import Definitions.hex_86.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FiniteVerticalRecursionStatement
import Definitions.hex_b9.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberLocalCycleStatement
import Definitions.hex_a5.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_UniformizerDivisorCycleNumberStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
namespace GlobalTheory.CompanionTheory.Ar.Num.GenInt
section SlopeTestRemainingChoices
variable {K : Type} {ι : K → Type}
end SlopeTestRemainingChoices
end GlobalTheory.CompanionTheory.Ar.Num.GenInt
namespace GlobalTheory.CompanionTheory.Ar.Num.GenInt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
end GlobalTheory.CompanionTheory.Ar.Num.GenInt
namespace GlobalTheory.CompanionTheory.Ar.Num
end GlobalTheory.CompanionTheory.Ar.Num


