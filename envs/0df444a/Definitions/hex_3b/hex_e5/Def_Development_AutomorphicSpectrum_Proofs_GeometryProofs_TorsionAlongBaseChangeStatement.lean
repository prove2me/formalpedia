-- Prove2me | Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:57.568311+00:00
-- url     : https://prove2.me/theorems/3be5decf-17a9-5780-8161-fd72c5e13e85
-- title:
--   Torsion Along Base Change Statement
-- statement:
--   Definitions and structural lemmas for Torsion Along Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorsionAlongBaseChangeStatement.lean

import Mathlib
import Definitions.hex_e8.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChange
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


