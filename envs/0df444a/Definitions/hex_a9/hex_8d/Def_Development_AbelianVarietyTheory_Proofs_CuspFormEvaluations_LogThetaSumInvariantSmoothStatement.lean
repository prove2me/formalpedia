-- Prove2me | Definitions.hex_a9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogThetaSumInvariantSmoothStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogThetaSumInvariantSmoothStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:06:55.062505+00:00
-- url     : https://prove2.me/theorems/a98d5872-4f7d-5b42-8259-43ab40efa3e9
-- title:
--   Log Theta Sum Invariant Smooth Statement
-- statement:
--   Definitions and structural lemmas for Log Theta Sum Invariant Smooth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LogThetaSumInvariantSmoothStatement.lean

import Mathlib
import Definitions.hex_a9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogThetaSumInvariantSmooth
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst
open scoped ContDiff


