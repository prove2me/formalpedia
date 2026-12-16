-- Prove2me | Definitions.hex_b0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalModelPowerFreeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalModelPowerFreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:38:11.531858+00:00
-- url     : https://prove2.me/theorems/b07c1231-07b5-58b3-9f8b-15ff2eca11d7
-- title:
--   Global Model Power Free Statement
-- statement:
--   Definitions and structural lemmas for Global Model Power Free Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GlobalModelPowerFreeStatement.lean

import Mathlib
import Definitions.hex_62.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalModelPowerFree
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


