-- Prove2me | solution 3 for BookProof.NavierStokesFlow.SecondQuant.fockOp_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:12.934059+00:00
-- url     : https://prove2.me/submissions/539baa10-40ae-4024-ae25-aafa3574197a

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fockOp; first | rfl | ring | abel | norm_num | simp_all | grind)
