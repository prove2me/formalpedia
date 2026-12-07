-- Prove2me | Definitions.hex_a6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnCutoffTopChernFormPoincareGrowth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnCutoffTopChernFormPoincareGrowth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:33:48.120594+00:00
-- url     : https://prove2.me/theorems/a6f21475-845b-5374-8d81-6a3596ad1f3a
-- title:
--   Integrable On Cutoff Top Chern Form Poincare Growth
-- statement:
--   Definitions and structural lemmas for Integrable On Cutoff Top Chern Form Poincare Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnCutoffTopChernFormPoincareGrowth.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnOffCoordinateHyperplanesOfPoincareBoStatement
import Definitions.hex_1d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPolarisedTopChernCoeffLeOfWeightedBoundStatement
import Definitions.hex_c2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPolarisedTopChernCoeff
import Definitions.hex_de.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareCoordinateLengthMemIccAndPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
namespace GlobalTheory.GoodTop
end GlobalTheory.GoodTop


