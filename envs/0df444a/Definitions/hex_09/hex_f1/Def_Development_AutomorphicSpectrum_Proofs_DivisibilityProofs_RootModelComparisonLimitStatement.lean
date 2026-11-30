-- Prove2me | Definitions.hex_09.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelComparisonLimitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelComparisonLimitStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:40:01.292857+00:00
-- url     : https://prove2.me/theorems/09f1d723-2c5a-5636-b4b3-05fafe8ec494
-- title:
--   Root Model Comparison Limit Statement
-- statement:
--   Definitions and structural lemmas for Root Model Comparison Limit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootModelComparisonLimitStatement.lean

import Mathlib
import Definitions.hex_d0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelComparisonLimit
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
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


