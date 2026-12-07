-- Prove2me | solution 2 for BookProof.ChapterConditional.pMarg_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:59:31.682394+00:00
-- url     : https://prove2.me/submissions/a1428dc6-4dc7-4508-9f87-5d501be15856

-- Generated from ChapterConditional.lean — theorem BookProof.ChapterConditional.pMarg_nonneg
import Mathlib
import Definitions.hex_6a.hex_2e.Def_ChapterConditional
open BookProof.ChapterConditional


open scoped BigOperators Matrix
open Finset


variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
variable {𝕜 : Type*} [RCLike 𝕜]


omit [Fintype X] [DecidableEq X] in
theorem solution (B : Matrix Y X 𝕜) (x : X) : 0 ≤ pMarg B x := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
