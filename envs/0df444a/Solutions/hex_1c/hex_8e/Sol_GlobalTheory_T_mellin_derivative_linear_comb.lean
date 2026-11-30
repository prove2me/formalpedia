-- Prove2me | solution 1 for GlobalTheory.T.mellin_derivative_linear_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:33:03.668329+00:00
-- url     : https://prove2.me/submissions/c28458d2-3b38-4d1e-8f94-de0f6f0b4d42

import Mathlib
import Definitions.hex_56.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearComb
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearCombStatement
import Theorems.hex_99.hex_35.Thm_GlobalTheory_MellinDerivLinear_isMellinDeriv_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → ℝ → ℂ) (T : ι → ℂ), (∀ i ∈ s, IsMellinDeriv (F i) (T i)) → IsMellinDeriv (fun u => ∑ i ∈ s, c i * F i u) (∑ i ∈ s, c i * T i) := by
  first | exact @GlobalTheory.MellinDerivLinear.isMellinDeriv_sum | exact GlobalTheory.MellinDerivLinear.isMellinDeriv_sum | (intros; apply GlobalTheory.MellinDerivLinear.isMellinDeriv_sum <;> assumption)
end _root_.GlobalTheory.T
