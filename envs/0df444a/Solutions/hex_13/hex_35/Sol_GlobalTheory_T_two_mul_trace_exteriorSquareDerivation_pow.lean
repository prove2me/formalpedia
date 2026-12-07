-- Prove2me | solution 1 for GlobalTheory.T.two_mul_trace_exteriorSquareDerivation_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:28:07.983234+00:00
-- url     : https://prove2.me/submissions/c1559e69-1292-4ed4-805d-a8c3a4c319bf

import Mathlib
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPow
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_01.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPowStatement
import Theorems.hex_e8.hex_30.Thm_GlobalTheory_GoodMetric_ChernSpan_two_mul_trace_wedge2Lie_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {M : ℕ} (L : Matrix (Fin M) (Fin M) R) (i : ℕ), 2 * ((wedge2Lie L) ^ i).trace = ((kron L 1 + kron 1 L) ^ i).trace - 2 ^ i * (L ^ i).trace := by
  first | exact @GlobalTheory.GoodMetric.ChernSpan.two_mul_trace_wedge2Lie_pow | exact GlobalTheory.GoodMetric.ChernSpan.two_mul_trace_wedge2Lie_pow | (intros; apply GlobalTheory.GoodMetric.ChernSpan.two_mul_trace_wedge2Lie_pow <;> assumption)
end _root_.GlobalTheory.T
