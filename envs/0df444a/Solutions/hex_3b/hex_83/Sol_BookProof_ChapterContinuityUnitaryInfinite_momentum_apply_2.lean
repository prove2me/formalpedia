-- Prove2me | solution 2 for BookProof.ChapterContinuityUnitaryInfinite.momentum_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:31.493276+00:00
-- url     : https://prove2.me/submissions/ed1aa274-1ac2-4017-9a52-72a14bc07789

-- Generated from ChapterContinuityUnitaryInfinite.lean — theorem BookProof.ChapterContinuityUnitaryInfinite.momentum_apply
import Mathlib
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
open BookProof.ChapterContinuityUnitaryInfinite







open scoped ENNReal InnerProductSpace
theorem solution (f : L2Z) (k : ℤ) :
    ((momentum f : L2Z) : ℤ → ℂ) k
      = (-Complex.I / 2) * ((f : ℤ → ℂ) (k + 1) - (f : ℤ → ℂ) (k - 1)) := by 
  rfl
