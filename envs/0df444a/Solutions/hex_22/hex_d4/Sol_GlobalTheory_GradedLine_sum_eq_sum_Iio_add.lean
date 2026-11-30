-- Prove2me | solution 1 for GlobalTheory.GradedLine.sum_eq_sum_Iio_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:04:15.65597+00:00
-- url     : https://prove2.me/submissions/f7244bff-ce34-4bf5-812b-eaafe4b9eba6

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
namespace GlobalTheory.GradedLine
theorem _root_.solution {n : ℕ} (f : Fin n → ℂ) (i : Fin n) (hf : ∀ l, i < l → f l = 0) :
    ∑ l, f l = ∑ l ∈ Finset.Iio i, f l + f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => l < i), Finset.filter_gt_eq_Iio]
  congr 1
  refine Finset.sum_eq_single i (fun l hl hli => hf l ?_) (fun h => absurd (by simp) h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
  exact lt_of_le_of_ne hl (Ne.symm hli)
end GlobalTheory.GradedLine
