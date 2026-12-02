-- Prove2me | Definitions.hex_1c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogThetaSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogThetaSumStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:19.728184+00:00
-- url     : https://prove2.me/theorems/1cfc13eb-b7c9-568a-b35b-2947ffd48d85
-- title:
--   Levi Log Theta Sum Statement
-- statement:
--   Definitions and structural lemmas for Levi Log Theta Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/LeviLogThetaSumStatement.lean

import Mathlib
import Definitions.hex_06.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogThetaSum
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


