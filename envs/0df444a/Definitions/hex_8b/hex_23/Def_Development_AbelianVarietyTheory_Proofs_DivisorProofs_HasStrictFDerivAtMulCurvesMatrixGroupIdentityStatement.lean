-- Prove2me | Definitions.hex_8b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictFDerivAtMulCurvesMatrixGroupIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictFDerivAtMulCurvesMatrixGroupIdentityStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:53:21.814649+00:00
-- url     : https://prove2.me/theorems/8b237d65-492f-4784-8189-8ec0211ff193
-- title:
--   Has Strict FDeriv At Mul Curves Matrix Group Identity Statement
-- statement:
--   Definitions and structural lemmas for Has Strict FDeriv At Mul Curves Matrix Group Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasStrictFDerivAtMulCurvesMatrixGroupIdentityStatement.lean

import Mathlib
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasStrictFDerivAtMulCurvesMatrixGroupIdentity
import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseFrame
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


