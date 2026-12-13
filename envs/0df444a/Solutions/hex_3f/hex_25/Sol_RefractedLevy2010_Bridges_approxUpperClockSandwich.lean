-- Prove2me | solution 1 for RefractedLevy2010.Bridges.approxUpperClockSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:59:35.782368+00:00
-- url     : https://prove2.me/submissions/0aeb093d-2661-4c17-ad07-925ff6f6e0ef

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} (U V : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (K : ℝ≥0) (a ε : ℝ) (h : ∀ t ≤ K, |V t ω-U t ω| ≤ ε) :
    min (upper U (a-ε) ω) (K : ℝ≥0∞) ≤ min (upper V a ω) (K : ℝ≥0∞) ∧
    min (upper V a ω) (K : ℝ≥0∞) ≤ min (upper U (a+ε) ω) (K : ℝ≥0∞) := by
  have hcmp (F G : ℝ≥0 → Ω → ℝ) (b c : ℝ)
      (hAbove : ∀ t ≤ K, c < G t ω → b < F t ω) :
      min (upper F b ω) (K : ℝ≥0∞) ≤ min (upper G c ω) (K : ℝ≥0∞) := by
    refine le_min (le_iInf₂ fun t ht => ?_) (min_le_right _ _)
    by_cases hk : t ≤ K
    · exact (min_le_left _ _).trans ((iInf_le _ t).trans (iInf_le _ ⟨ht.1,hAbove t hk ht.2⟩))
    · exact (min_le_right _ _).trans (ENNReal.coe_le_coe.mpr (le_of_not_ge hk))
  refine ⟨hcmp U V (a-ε) a ?_, hcmp V U a (a+ε) ?_⟩
  · intro t ht H
    linarith [(abs_le.mp (h t ht)).2]
  · intro t ht H
    linarith [(abs_le.mp (h t ht)).1]
