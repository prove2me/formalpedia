-- Prove2me | Definitions.hex_f1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NonemptyTorusAt
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NonemptyTorusAt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:11:02.59559+00:00
-- url     : https://prove2.me/theorems/f14961ec-ca0f-504c-851e-0838b8b05032
-- title:
--   Nonempty Torus At
-- statement:
--   Definitions and structural lemmas for Nonempty Torus At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/NonemptyTorusAt.lean

import Mathlib
import Definitions.hex_b0.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BasePsiLeviLowerBound
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_b0.hex_bc.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_OfRealNormSqSumMul
import Definitions.hex_0c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumSqMulIInfHeightLeCard
import Definitions.hex_f0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsGeneratorsLattice
import Definitions.hex_a9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogThetaSumInvariantSmoothStatement
import Definitions.hex_1c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LeviLogThetaSumStatement
import Definitions.hex_fd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_TorusAtExists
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
namespace GlobalTheory.ThetaWeight
end GlobalTheory.ThetaWeight


