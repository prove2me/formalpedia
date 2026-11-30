-- Prove2me | Definitions.hex_2d.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLift
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T10:53:04.978267+00:00
-- url     : https://prove2.me/theorems/2d8080b0-d348-5fae-a066-c4601828358f
-- title:
--   Formal Germ Jet Lift
-- statement:
--   Definitions and structural lemmas for Formal Germ Jet Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FormalGermJetLift.lean

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ab.hex_28.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CgTaylor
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
namespace GlobalTheory.CompanionTheory.Ar.FibreTaylor
end GlobalTheory.CompanionTheory.Ar.FibreTaylor


