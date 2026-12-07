-- Prove2me | solution 2 for BookProof.ChapterTrajectory.transProb_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:02:03.9715+00:00
-- url     : https://prove2.me/submissions/32a9d840-332a-4b64-9b1c-cb6f7524d844

-- Generated from ChapterTrajectory.lean — theorem BookProof.ChapterTrajectory.transProb_nonneg
import Mathlib
import Definitions.hex_9c.hex_fb.Def_ChapterTrajectory
open BookProof.ChapterTrajectory


open scoped BigOperators Matrix


variable {n : ℕ}
theorem solution (V : Matrix (Fin n) (Fin n) ℂ) (f a : Fin n) :
    0 ≤ transProb V f a := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
