-- Prove2me | Definitions.hex_56.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentPowerFreeConjInjectiveStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentPowerFreeConjInjectiveStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T06:48:47.006619+00:00
-- url     : https://prove2.me/theorems/56d918af-9d71-56da-9d51-551cca101543
-- title:
--   Tangent Power Free Conj Injective Statement
-- statement:
--   Definitions and structural lemmas for Tangent Power Free Conj Injective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TangentPowerFreeConjInjectiveStatement.lean

import Mathlib
import Definitions.hex_b2.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentPowerFreeConjInjective
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


