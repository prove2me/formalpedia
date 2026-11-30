-- Prove2me | Definitions.hex_0b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralProdChartCoordinatesEqProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralProdChartCoordinatesEqProd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:39:41.909872+00:00
-- url     : https://prove2.me/theorems/0bdda2d3-8645-536e-83ab-630269bb91d8
-- title:
--   Lintegral Prod Chart Coordinates Eq Prod
-- statement:
--   Definitions and structural lemmas for Lintegral Prod Chart Coordinates Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralProdChartCoordinatesEqProd.lean

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_ExhaustionFrames
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.ExhaustionFrames GlobalTheory.IntBall
open scoped ENNReal Matrix
namespace GlobalTheory.IntBall
noncomputable section
end
end GlobalTheory.IntBall


