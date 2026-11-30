-- Prove2me | solution 1 for GlobalTheory.T.weilOperator_rationalTranslate_mem_thetaFunctions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:48:18.525728+00:00
-- url     : https://prove2.me/submissions/4b974dd5-9862-4163-bff7-227251342a52

import Mathlib
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_a7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctionsStatement
import Theorems.hex_9f.hex_31.Thm_GlobalTheory_FinWeil_RatTransl_wd_mem_TT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' : ℕ) (z : Matrix (Fin N') (Fin N) D.host.E), ∀ F ∈ TT D (tor0 D cc δ) N N', Wd D (tor0 D cc δ) (pt D (tor0 D cc δ) δ z) F ∈ TT D (tor0 D cc δ) N N' := by
  first | exact @GlobalTheory.FinWeil.RatTransl.wd_mem_TT | exact GlobalTheory.FinWeil.RatTransl.wd_mem_TT | (intros; apply GlobalTheory.FinWeil.RatTransl.wd_mem_TT <;> assumption)
end _root_.GlobalTheory.T
