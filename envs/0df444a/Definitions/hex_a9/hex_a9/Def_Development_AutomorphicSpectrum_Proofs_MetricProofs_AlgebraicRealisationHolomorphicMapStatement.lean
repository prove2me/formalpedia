-- Prove2me | Definitions.hex_a9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicRealisationHolomorphicMapStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicRealisationHolomorphicMapStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:35.183051+00:00
-- url     : https://prove2.me/theorems/a9a9f4a0-5138-5409-ba31-21a9db3e3458
-- title:
--   Algebraic Realisation Holomorphic Map Statement
-- statement:
--   Definitions and structural lemmas for Algebraic Realisation Holomorphic Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AlgebraicRealisationHolomorphicMapStatement.lean

import Mathlib
import Definitions.hex_db.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicRealisationHolomorphicMap
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)


