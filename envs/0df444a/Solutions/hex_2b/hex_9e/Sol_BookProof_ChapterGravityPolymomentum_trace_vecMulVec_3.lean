-- Prove2me | solution 3 for BookProof.ChapterGravityPolymomentum.trace_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:18.252485+00:00
-- url     : https://prove2.me/submissions/956b3144-5d1f-4593-a6ca-77a1791066ff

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold vecMulVec; try unfold trace; first | rfl | omega | ring | norm_num | simp_all | grind)
