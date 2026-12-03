-- Prove2me | Definitions.hex_55.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComparisonOfInputsAvoidance
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComparisonOfInputsAvoidance
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:04:34.405316+00:00
-- url     : https://prove2.me/theorems/551be070-98cb-5033-a3c5-c6a91e8f5cb7
-- title:
--   Comparison Of Inputs Avoidance
-- statement:
--   Definitions and structural lemmas for Comparison Of Inputs Avoidance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ComparisonOfInputsAvoidance.lean

import Mathlib
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_19.hex_42.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TopCmp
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


