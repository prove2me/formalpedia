-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.pushforward_blockNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:00.649364+00:00
-- url     : https://prove2.me/submissions/50c6b41c-8126-45a9-afb2-fc5adc0bf33f

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks

noncomputable section

/-! Finite classical blocks, with the unhalved sum of genuine block norms.
The generic normed-space algebra will be instantiated with HermitianTC. -/
open scoped BigOperators
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [NormedSpace ℝ V]

theorem solution (h : Z → K) (x : Z → V) :
    blockNorm (pushforward h x) ≤ blockNorm x := by
  calc
    _ ≤ ∑ k, ∑ z, ‖if h z = k then x z else 0‖ :=
      Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [apply_ite norm, norm_zero]
      simp [blockNorm]
