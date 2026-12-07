-- Prove2me | solution 2 for BookProof.NavierStokesFlow.ThreeComponent.diagHop_amp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:17:27.793821+00:00
-- url     : https://prove2.me/submissions/d28a3d54-654c-4b39-b460-480cb6b28be6

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.diagHop_amp
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i : Fin 3) : (diagHop A c i).amp = ampDiag A i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
