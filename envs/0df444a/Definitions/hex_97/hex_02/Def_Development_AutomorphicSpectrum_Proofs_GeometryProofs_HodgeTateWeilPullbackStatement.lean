-- Prove2me | Definitions.hex_97.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilPullbackStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:25:31.3526+00:00
-- url     : https://prove2.me/theorems/97024efb-6a9f-5eac-a2ce-f18c1c7fa7ea
-- title:
--   Hodge Tate Weil Pullback Statement
-- statement:
--   Definitions and structural lemmas for Hodge Tate Weil Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTateWeilPullbackStatement.lean

import Mathlib
import Definitions.hex_4b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilPullback
import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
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


