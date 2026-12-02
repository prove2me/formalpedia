-- Prove2me | Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T15:54:42.708032+00:00
-- url     : https://prove2.me/theorems/8dfedcac-63d1-5c3c-bc81-a1af4d42f414
-- title:
--   Formal Germ Jet Lift Statement
-- statement:
--   Definitions and structural lemmas for Formal Germ Jet Lift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FormalGermJetLiftStatement.lean

import Mathlib
import Definitions.hex_2d.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLift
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


