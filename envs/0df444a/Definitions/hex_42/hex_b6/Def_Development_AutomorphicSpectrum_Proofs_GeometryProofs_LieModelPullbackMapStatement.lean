-- Prove2me | Definitions.hex_42.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMapStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMapStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:32:07.471297+00:00
-- url     : https://prove2.me/theorems/42b6261e-d361-57a2-bcb9-51a4bd822834
-- title:
--   Lie Model Pullback Map Statement
-- statement:
--   Definitions and structural lemmas for Lie Model Pullback Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelPullbackMapStatement.lean

import Mathlib
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar


