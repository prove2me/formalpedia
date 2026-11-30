-- Prove2me | solution 1 for IncoherentPurity.Adaptive.Supplement.nonadaptive_copy_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:36:03.091677+00:00
-- url     : https://prove2.me/submissions/4bbb4bf1-9b5a-44d1-a11a-67136be9fcc0

import Definitions.hex_e1.hex_35.Def_IncoherentPurity_Adaptive_Supplement_Spike
import Theorems.hex_5b.hex_f7.Thm_IncoherentPurity_Adaptive_nonadaptive_upper
import Theorems.hex_c3.hex_93.Thm_IncoherentPurity_Adaptive_Supplement_nonadaptive_lower

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive IncoherentPurity.Adaptive.Supplement

theorem solution : ∃ (c C ε₀ : ℝ) (d₀ : ℕ),
  0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ 1 < d₀ ∧
  ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    (∃ (N : ℕ) (P : Protocol d), IsNonadaptive P ∧ Succeeds P N ε ∧
      (N : ℝ) ≤ C * max ((d : ℝ)/ε^2) ((d : ℝ)*Real.sqrt d/ε)) ∧
    (∀ (N : ℕ) (P : Protocol d), IsNonadaptive P → Succeeds P N ε →
      c * max ((d : ℝ)/ε^2) ((d : ℝ)*Real.sqrt d/ε) ≤ (N : ℝ)) := by
  obtain ⟨C, hC, hU⟩ := nonadaptive_upper
  obtain ⟨c, e, d1, hc, he, hd1, hL⟩ := nonadaptive_lower
  refine ⟨c, C, min e (1/4), max d1 2, hc, hC, lt_min he (by norm_num),
    lt_max_of_lt_left hd1, ?_⟩
  intro d hd ε hε hεle
  refine ⟨?_, ?_⟩
  · obtain ⟨N, P, hna, hS, hN⟩ := hU d (le_trans (le_max_right _ _) hd) ε hε
      (le_trans hεle (min_le_right _ _))
    exact ⟨N, P, hna, hS, by rw [max_comm]; exact hN⟩
  · intro N P hna hS
    have := hL d (le_trans (le_max_left _ _) hd) ε hε (le_trans hεle (min_le_left _ _)) N P hna hS
    rw [max_comm]; exact this
