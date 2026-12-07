-- Prove2me | solution 2 for BookProof.ChapterConditional.pMarg_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:06.449322+00:00
-- url     : https://prove2.me/submissions/51f55c40-ca37-4bbb-bff2-b30601cdef2d

-- Generated from ChapterConditional.lean — theorem BookProof.ChapterConditional.pMarg_eq_sum
import Mathlib
import Definitions.hex_6a.hex_2e.Def_ChapterConditional
open BookProof.ChapterConditional


open scoped BigOperators Matrix
open Finset


variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
variable {𝕜 : Type*} [RCLike 𝕜]


omit [Fintype X] [DecidableEq X] in
theorem solution (B : Matrix Y X 𝕜) (x : X) :
    pMarg B x = ∑ y, pJoint B x y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
