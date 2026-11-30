-- Prove2me | solution 1 for GlobalTheory.T.torsionTranslatesSpan_taylorCoeffs_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:14:32.60751+00:00
-- url     : https://prove2.me/submissions/6f6292c4-fdea-4fb3-b36f-1284a14193ff

import Mathlib
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslatesSpanTaylorCoeffsAlgebraic
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_df.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslatesSpanTaylorCoeffsAlgebraicStatement
import Theorems.hex_6a.hex_ed.Thm_GlobalTheory_ThetaConj_translates_coef_algebraic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), OnB D b → ∀ F ∈ Tr D (tor0 D cc δ) b, Differentiable ℂ F ∧ CoefIn D F Qbar := by
  first | exact @GlobalTheory.ThetaConj.translates_coef_algebraic | exact GlobalTheory.ThetaConj.translates_coef_algebraic | (intros; apply GlobalTheory.ThetaConj.translates_coef_algebraic <;> assumption)
end _root_.GlobalTheory.T
