-- Prove2me | solution 2 for BookProof.NavierStokesFlow.ThreeComponent.rotHop_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:45.346252+00:00
-- url     : https://prove2.me/submissions/3544f6f6-788e-4cd0-8c64-ea7df211748e

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.rotHop_shift
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i k : Fin 3) : (rotHop A c i k).shift = shRot i k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
