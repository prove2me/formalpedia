-- Prove2me | solution 2 for BookProof.NavierStokesFlow.SecondQuant.fockOp_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:08.414813+00:00
-- url     : https://prove2.me/submissions/f8114205-dc64-42d2-bfc4-30cc553198d3

-- Generated from ChapterNavierStokesFockFarisLavine.lean — theorem BookProof.NavierStokesFlow.SecondQuant.fockOp_sub
import Mathlib
import Definitions.hex_ff.hex_05.Def_ChapterNavierStokesFockFarisLavine
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SecondQuant








open scoped ENNReal



open FarisLavineLift

variable {ι : Type*}
variable {S : ι → Type*} [∀ m, NormedAddCommGroup (S m)] [∀ m, InnerProductSpace ℂ (S m)]
variable {D : ∀ m, Submodule ℂ (S m)}
theorem solution (A B : ∀ m, D m →ₗ[ℂ] D m) :
    fockOp (fun m => A m - B m) = fockOp A - fockOp B := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
