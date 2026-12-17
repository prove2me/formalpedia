-- Prove2me | Definitions.hex_1f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptProjectiveModelStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptProjectiveModelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:41:39.472683+00:00
-- url     : https://prove2.me/theorems/1f463a9b-53ef-5c02-b627-5819219df579
-- title:
--   Hodge Cpt Projective Model Statement
-- statement:
--   Definitions and structural lemmas for Hodge Cpt Projective Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptProjectiveModelStatement.lean

import Mathlib
import Definitions.hex_a6.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptProjectiveModel
import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar


