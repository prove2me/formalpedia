-- Prove2me | solution 2 for BookProof.ChapterAttentionSink.sink_denom_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:34.898841+00:00
-- url     : https://prove2.me/submissions/38dc83c2-4073-4add-b779-d1245953977a

-- Generated from ChapterAttentionSink.lean — theorem BookProof.ChapterAttentionSink.sink_denom_pos
import Definitions.hex_72.hex_c8.Def_ChapterObservableExpectation
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_0c.hex_c4.Def_ChapterAttentionSink
open BookProof.ChapterAttentionSink


open scoped BigOperators

noncomputable section


open BookProof.ChapterObservableExpectation BookProof.ChapterSoftmaxSharpness

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem solution (beta s0 : ℝ) (s : Fin m → ℝ) :
    0 < Real.exp (beta * s0) + ∑ l, Real.exp (beta * s l) := by 
  first | positivity | simp
