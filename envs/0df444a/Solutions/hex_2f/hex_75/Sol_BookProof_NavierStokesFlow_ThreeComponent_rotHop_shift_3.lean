-- Prove2me | solution 3 for BookProof.NavierStokesFlow.ThreeComponent.rotHop_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:00.064109+00:00
-- url     : https://prove2.me/submissions/bb24e938-129b-474a-b4e9-ab77654921da

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.rotHop_shift
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i k : Fin 3) : (rotHop A c i k).shift = shRot i k := by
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
  | (try unfold rotHop; try unfold shift; try unfold shRot; first | rfl | omega | ring | norm_num | simp_all | grind)
