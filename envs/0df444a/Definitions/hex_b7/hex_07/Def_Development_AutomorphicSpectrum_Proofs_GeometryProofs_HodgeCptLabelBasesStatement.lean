-- Prove2me | Definitions.hex_b7.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptLabelBasesStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptLabelBasesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:26:53.545368+00:00
-- url     : https://prove2.me/theorems/b70781cd-26bf-5c61-b279-d037c263cd17
-- title:
--   Hodge Cpt Label Bases Statement
-- statement:
--   Definitions and structural lemmas for Hodge Cpt Label Bases Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptLabelBasesStatement.lean

import Mathlib
import Definitions.hex_32.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptLabelBases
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


