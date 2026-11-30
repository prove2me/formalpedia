-- Prove2me | Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryNearOneEqChartMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryNearOneEqChartMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:15:29.316622+00:00
-- url     : https://prove2.me/theorems/dc43ff9f-5476-4605-9cfa-dc4594baaa94
-- title:
--   Special Unitary Near One Eq Chart Mul
-- statement:
--   Definitions and structural lemmas for Special Unitary Near One Eq Chart Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryNearOneEqChartMul.lean

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
import Definitions.hex_0f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulNearOneLuSplitSmallChartStatement
import Definitions.hex_82.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalPhaseFrameSmallAnglesStatement
import Definitions.hex_e9.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvSectionMulEntriesNearOneStatement
import Definitions.hex_7b.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfC
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open scoped ENNReal
noncomputable section
namespace GlobalTheory
end GlobalTheory


