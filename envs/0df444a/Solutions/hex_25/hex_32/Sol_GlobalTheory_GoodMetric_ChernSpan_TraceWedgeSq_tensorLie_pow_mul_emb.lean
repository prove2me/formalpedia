-- Prove2me | solution 1 for GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.tensorLie_pow_mul_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:52:28.93604+00:00
-- url     : https://prove2.me/submissions/292b7d7b-985a-4bf3-aad9-ef6ceec8b332

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPow
import Theorems.hex_af.hex_81.Thm_GlobalTheory_GoodMetric_ChernSpan_TraceWedgeSq_tensorLie_mul_emb
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq
variable {R : Type} [CommRing R] {M : ℕ}
namespace GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq
theorem _root_.solution (L : Matrix (Fin M) (Fin M) R) (n : ℕ) :
    tensorLie L ^ n * emb R M = emb R M * wedgeLieRaw L ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, tensorLie_mul_emb, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
end GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq
