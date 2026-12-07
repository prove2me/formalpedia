-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:09.707837+00:00
-- url     : https://prove2.me/submissions/c498fd77-449a-4caa-86a2-b415c961c626

-- Generated from ChapterNavierStokesSignedShift.lean — theorem BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_shift
import Mathlib
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignedShift
open BookProof.NavierStokesFlow.SignedShift.SignedHop









open scoped ENNReal




variable {ι : Type*}



variable {sym : ι → ℝ} (S : SignedHop ι sym)
theorem solution : S.maj.shift = S.shift := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
