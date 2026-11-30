-- Prove2me | Definitions.hex_02.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongGroupPullbackStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongGroupPullbackStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:26:00.227171+00:00
-- url     : https://prove2.me/theorems/02002e10-43b9-57aa-8a92-2b97eb84a02f
-- title:
--   Torsion Along Group Pullback Statement
-- statement:
--   Definitions and structural lemmas for Torsion Along Group Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionAlongGroupPullbackStatement.lean

import Mathlib
import Definitions.hex_d9.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongGroupPullback
import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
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


