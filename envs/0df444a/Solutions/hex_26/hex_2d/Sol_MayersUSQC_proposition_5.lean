-- Prove2me | solution 1 for MayersUSQC.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:22:46.714727+00:00
-- url     : https://prove2.me/submissions/bafc157e-8f6f-4c53-83d5-ded06d5dc441

import Mathlib

theorem solution {Y : Type*} (p : PMF Y) (a : Y → ℝ) (μ q : ℝ) (hμ : 0 < μ)
    (ha : ∀ y, 0 < a y) (hsum : Summable a) (hle : ∑' y, a y ≤ μ) (hq : 0 < q) :
    p.toOuterMeasure {y | q * μ * (p y).toReal ≤ a y} ≤ ENNReal.ofReal (1 / q) := by
  have hqμ : 0 < q * μ := mul_pos hq hμ
  have hs : Summable fun y => a y / (q * μ) := hsum.div_const _
  rw [PMF.toOuterMeasure_apply]
  calc ∑' y, Set.indicator {y | q * μ * (p y).toReal ≤ a y} (fun y => p y) y
      ≤ ∑' y, ENNReal.ofReal (a y / (q * μ)) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        by_cases h : q * μ * (p y).toReal ≤ a y
        · rw [Set.indicator_of_mem (by exact h)]
          rw [← ENNReal.ofReal_toReal (p.apply_ne_top y)]
          apply ENNReal.ofReal_le_ofReal
          rw [le_div_iff₀ hqμ]; linarith
        · rw [Set.indicator_of_notMem (by exact h)]; exact zero_le
    _ = ENNReal.ofReal (∑' y, a y / (q * μ)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun y => by have := ha y; positivity) hs).symm
    _ ≤ ENNReal.ofReal (1 / q) := by
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_div_const, div_le_div_iff₀ hqμ hq]
        nlinarith
