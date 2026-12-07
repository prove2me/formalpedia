-- Prove2me | solution 2 for BookProof.ChapterGravityPolymomentum.trace_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:06.62648+00:00
-- url     : https://prove2.me/submissions/9cfb2888-6d61-4e5f-b6ae-f378d564c5b4

-- Generated from ChapterGravityPolymomentum.lean — theorem BookProof.ChapterGravityPolymomentum.trace_vecMulVec
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
import Mathlib
import Definitions.hex_78.hex_a9.Def_ChapterGravityPolymomentum
open BookProof.ChapterGravityPolymomentum



open Matrix
open scoped BigOperators
open BookProof.ChapterGravityProjector
theorem solution (w u : Fin 4 → ℝ) :
    (vecMulVec w u).trace = ∑ a, w a * u a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
