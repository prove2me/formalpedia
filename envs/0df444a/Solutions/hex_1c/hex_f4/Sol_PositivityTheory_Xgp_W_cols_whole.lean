-- Prove2me | solution 1 for PositivityTheory.Xgp.W.cols_whole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:17:26.542374+00:00
-- url     : https://prove2.me/submissions/5fa6a24a-98ee-49b9-9b9d-8a871e9b4a46

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_90.hex_a3.Thm_PositivityTheory_Xgp_W_mem_stepCols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
namespace PositivityTheory.Xgp.W
theorem _root_.solution (hj : j ≤ N) {b : Fin N} (hp : ¬ IsProperStep N j b) :
    ((b : ℕ) + 1 = j ∧ stepCols N j b = wIdx N j) ∨ ((b : ℕ) + 1 ≠ j ∧ (b : ℕ) + 1 = N ∧ stepCols N j b = omIdx N j) := by
  by_cases h : (b : ℕ) + 1 = j
  · refine Or.inl ⟨h, ?_⟩
    ext c
    have := c.2
    rw [mem_stepCols]; simp only [wIdx, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · have h' : (b : ℕ) + 1 = N := by by_contra h'; exact hp ⟨h, h'⟩
    refine Or.inr ⟨h, h', ?_⟩
    ext c
    rw [mem_stepCols]; simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and]; omega
end PositivityTheory.Xgp.W
