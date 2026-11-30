-- Prove2me | solution 1 for GlobalTheory.T.remainder_sum_converges
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:40:22.667596+00:00
-- url     : https://prove2.me/submissions/a5fed3b6-d33e-4370-b1a2-5ec13336c649

import Mathlib
import Definitions.hex_dd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderSumConverges
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_1e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderSumConvergesStatement
import Theorems.hex_8f.hex_f9.Thm_GlobalTheory_Mean4_restTerm_sum_tendsto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (B₀ : ℝ) (Q : D.what₂.Tau → ℕ → Pol D.what₂.Tau Y.N), 0 ≤ B₀ → ∃ L : ℝ, Tendsto (fun B : ℕ => ∑ p ∈ newPrimes Y B₀ B, restTerm Y p Q) atTop (𝓝 L) := by
  first | exact @GlobalTheory.Mean4.restTerm_sum_tendsto | exact GlobalTheory.Mean4.restTerm_sum_tendsto | (intros; apply GlobalTheory.Mean4.restTerm_sum_tendsto <;> assumption)
end _root_.GlobalTheory.T
