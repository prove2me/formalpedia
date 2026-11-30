-- Prove2me | solution 1 for GlobalTheory.NormSum.onB_parseval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:18:58.03512+00:00
-- url     : https://prove2.me/submissions/b43584ea-efbf-49ca-afd8-b96b11f7b674

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_02.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalTransitionDetMulConjEqOne
import Theorems.hex_de.hex_43.Thm_GlobalTheory_NormSum_hYY_herm
import Theorems.hex_13.hex_81.Thm_GlobalTheory_NormSum_onB_expand
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum
namespace GlobalTheory.NormSum
theorem _root_.solution (D : D7) (h : TraceMapNormalisation D) {N N' r : ℕ} (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (hb : OnB D b) (x y : Matrix (Fin N') (Fin N) D.host.E) :
    D.host.φ₀ ((hYY D x y : D.host.K) : D.host.E) =
      ∑ i, D.host.φ₀ ((hYY D x (b i) : D.host.K) : D.host.E) *
        starRingEnd ℂ (D.host.φ₀ ((hYY D y (b i) : D.host.K) : D.host.E)) := by
  have h1 : hYY D x y = ∑ i, hYY D x (b i) * hYY D (b i) y := by
    change hYYLeft D y x = _
    conv_lhs => rw [onB_expand D b hb x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  have h2 := congrArg (D.host.φ₀.comp (algebraMap D.host.K D.host.E)) h1
  rw [map_sum] at h2
  refine h2.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, ← hYY_herm D h y (b i)]
  rfl
end GlobalTheory.NormSum
