-- Prove2me | Definitions.hex_5d.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptFlagStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptFlagStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:34:15.377509+00:00
-- url     : https://prove2.me/theorems/5dae2349-163c-528b-9064-fa5419eb4a75
-- title:
--   Twisted Hodge Cpt Flag Statement
-- statement:
--   Definitions and structural lemmas for Twisted Hodge Cpt Flag Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedHodgeCptFlagStatement.lean

import Mathlib
import Definitions.hex_13.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptFlag
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar


