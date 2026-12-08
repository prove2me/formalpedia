-- Prove2me | solution 3 for BookProof.ChapterAttentionSink.sink_denom_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:01:07.863773+00:00
-- url     : https://prove2.me/submissions/76cfe3e1-a26b-4da9-9d34-314311fc1105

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
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold Real.exp; try unfold beta; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
