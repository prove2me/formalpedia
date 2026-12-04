-- Prove2me | Definitions.hex_d7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumKernelBallMeasureLeIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumKernelBallMeasureLeIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:50:47.433955+00:00
-- url     : https://prove2.me/theorems/d73bebf3-b5d7-5812-bab8-bad3eeaafec5
-- title:
--   Orbit Sum Kernel Ball Measure Le Integral
-- statement:
--   Definitions and structural lemmas for Orbit Sum Kernel Ball Measure Le Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitSumKernelBallMeasureLeIntegral.lean

import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_88.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumExpPotentialUniformBound
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoinConvBdd
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_ed.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNearOneMatrixNormBoundsStatement
import Definitions.hex_76.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
namespace GlobalTheory.BallSum
open ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.BallSum
namespace GlobalTheory.BallSum
open ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.BallSum
namespace GlobalTheory.BallSum
open ReciprocityTheory.ChartRestriction.G.AR.Up.PoinPf
end GlobalTheory.BallSum


