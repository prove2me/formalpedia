-- Prove2me | solution 1 for CCProphetSec.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:30:50.942705+00:00
-- url     : https://prove2.me/submissions/5f8d06d4-92e5-4478-a6df-8525e7dbdabd

import Theorems.hex_49.hex_e2.Thm_CCProphetSec_lemma_5_1
import Theorems.hex_10.hex_27.Thm_CCProphetSec_lemma_5_2

open MeasureTheory
open scoped NNReal
namespace CCProphetSec

end CCProphetSec

open CCProphetSec in
theorem solution :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ∃ k : ℕ, IsCompetitionComplexity IsGeneral ε k ∧
        c * Real.sqrt (Real.log (1 / ε)) ≤ k ∧ (k : ℝ) ≤ C * Real.sqrt (Real.log (1 / ε)) := by
  obtain ⟨C, ε1, hC, hε1, hU⟩ := lemma_5_1
  obtain ⟨c, ε2, hc, hε2, hL⟩ := lemma_5_2
  refine ⟨c, C, min ε1 ε2, hc, hC, lt_min hε1 hε2, fun ε hε => ?_⟩
  obtain ⟨k, hk, hkC⟩ := hU ε ⟨hε.1, le_trans hε.2 (min_le_left _ _)⟩
  refine ⟨k, hk, ?_, hkC⟩
  by_contra hlt
  push_neg at hlt
  exact hL ε ⟨hε.1, le_trans hε.2 (min_le_right _ _)⟩ k hk.1 hlt hk.2.1
