-- Prove2me | solution 2 for BookProof.NavierStokesFlow.ThreeComponent.pairHop_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:09.998546+00:00
-- url     : https://prove2.me/submissions/68dcbbd0-cd78-4219-bf38-abfbdea95ccc

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.pairHop_shift
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i k : Fin 3) : (pairHop A c i k).shift = shPair i k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
