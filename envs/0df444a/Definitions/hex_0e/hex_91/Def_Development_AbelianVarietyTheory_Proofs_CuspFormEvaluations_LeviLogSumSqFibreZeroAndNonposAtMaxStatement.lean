-- Prove2me | Definitions.hex_0e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogSumSqFibreZeroAndNonposAtMaxStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogSumSqFibreZeroAndNonposAtMaxStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:44:02.359538+00:00
-- url     : https://prove2.me/theorems/0e91b48a-1bb8-56a4-91f8-ff262433514e
-- title:
--   Levi Log Sum Sq Fibre Zero And Nonpos At Max Statement
-- statement:
--   Definitions and structural lemmas for Levi Log Sum Sq Fibre Zero And Nonpos At Max Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LeviLogSumSqFibreZeroAndNonposAtMaxStatement.lean

import Mathlib
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogSumSqFibreZeroAndNonposAtMax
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


