-- Prove2me | Definitions.hex_2c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeExistsFlatDatumLinearCombinationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeExistsFlatDatumLinearCombinationStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:32.688336+00:00
-- url     : https://prove2.me/theorems/2cad9aed-ac19-5213-9b02-dc40daddaab1
-- title:
--   Ae Exists Flat Datum Linear Combination Statement
-- statement:
--   Definitions and structural lemmas for Ae Exists Flat Datum Linear Combination Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/AeExistsFlatDatumLinearCombinationStatement.lean

import Mathlib
import Definitions.hex_1c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeExistsFlatDatumLinearCombination
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix


