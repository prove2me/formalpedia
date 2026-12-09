-- Prove2me | Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw
-- name    : AdaptiveRefresh_Main_ContinuousTapeLaw
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-09T19:52:55.594793+00:00
-- url     : https://prove2.me/theorems/c5e8d6f0-0495-514b-99b9-6a0f64d66b75
-- title:
--   Adaptive Sparsifier Revisited: continuous random tape law
-- statement:
--   The random tape is a countable sequence of independent real draws, each with the continuous uniform distribution on $[0,1)$. Its law is the product of Lebesgue measure restricted to $[0,1)$, which has mass one. This is the corrected random tape law for the Adaptive Sparsifier Revisited mission (STOC 2027 submission #894).
-- source:
--   Probst Gutenberg, Yeh, and Zöcklein, Adaptive Sparsifier Revisited, STOC 2027 submission #894, §4.2, printed p. 8, footnote 5. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/894.pdf

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum

namespace AdaptiveRefresh.Main

open MeasureTheory

private instance : IsProbabilityMeasure
    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

/-- Independent continuous uniform draws on the half-open unit interval. -/
noncomputable def continuousTapeLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)

instance : IsProbabilityMeasure continuousTapeLaw := by
  unfold continuousTapeLaw
  infer_instance

end AdaptiveRefresh.Main


