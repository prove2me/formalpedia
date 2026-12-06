-- Prove2me | Definitions.hex_56.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarJacobianDetEqZeroOfCompactSupport
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarJacobianDetEqZeroOfCompactSupport
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:58:37.393683+00:00
-- url     : https://prove2.me/theorems/560d5fb5-0560-502b-982c-73121649ebb3
-- title:
--   Integral Dbar Jacobian Det Eq Zero Of Compact Support
-- statement:
--   Definitions and structural lemmas for Integral Dbar Jacobian Det Eq Zero Of Compact Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarJacobianDetEqZeroOfCompactSupport.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetWirtingerAntiholomorphicDerivEqSumStatement
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAntiholomorphicDerivCompactSupportEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
namespace GlobalTheory.GoodTop
end GlobalTheory.GoodTop


