-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:04.016856+00:00
-- url     : https://prove2.me/submissions/70bb3b49-201a-4fe7-9f25-fe735fa284ca

-- Generated from ChapterNavierStokesSignedShift.lean — theorem BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_step
import Mathlib
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignedShift
open BookProof.NavierStokesFlow.SignedShift.SignedHop









open scoped ENNReal




variable {ι : Type*}



variable {sym : ι → ℝ} (S : SignedHop ι sym)
theorem solution : S.maj.step = S.step := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
