-- Prove2me | solution 3 for BookProof.ChapterContinuityUnitaryInfinite.momentum_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:12:06.348158+00:00
-- url     : https://prove2.me/submissions/30826edd-5d64-4358-8d8b-f733d1bec0e9

-- Generated from ChapterContinuityUnitaryInfinite.lean — theorem BookProof.ChapterContinuityUnitaryInfinite.momentum_apply
import Mathlib
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
open BookProof.ChapterContinuityUnitaryInfinite







open scoped ENNReal InnerProductSpace
theorem solution (f : L2Z) (k : ℤ) :
    ((momentum f : L2Z) : ℤ → ℂ) k
      = (-Complex.I / 2) * ((f : ℤ → ℂ) (k + 1) - (f : ℤ → ℂ) (k - 1)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
