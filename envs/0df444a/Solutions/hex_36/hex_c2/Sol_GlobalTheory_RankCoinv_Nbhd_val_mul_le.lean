-- Prove2me | solution 1 for GlobalTheory.RankCoinv.Nbhd.val_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:56:09.402067+00:00
-- url     : https://prove2.me/submissions/c2d87af2-bfc3-4e0b-b438-321e47626453

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientIntegralRowReductionStatement
import Definitions.hex_5a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRankNormalFormStatement
import Definitions.hex_61.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseNormalizationStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFunctionTwistedCoinvariantRankStatement
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_0c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankBoxFunctionStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.RankCoinv GlobalTheory.RankCoinv.Nbhd
variable {k : Type} [Field k] {Γ : Type*} [LinearOrderedCommMonoidWithZero Γ] (v : Valuation k Γ)
variable {X Y W : Type} [Fintype Y]
namespace GlobalTheory.RankCoinv.Nbhd
theorem _root_.solution {P : Matrix X Y k} {Z : Matrix Y W k} {s t : Γ} (hP : ∀ i a, v (P i a) ≤ s)
    (hZ : ∀ a j, v (Z a j) ≤ t) (i : X) (j : W) : v ((P * Z) i j) ≤ s * t := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun a _ => ?_
  rw [map_mul]; exact mul_le_mul' (hP i a) (hZ a j)
end GlobalTheory.RankCoinv.Nbhd
