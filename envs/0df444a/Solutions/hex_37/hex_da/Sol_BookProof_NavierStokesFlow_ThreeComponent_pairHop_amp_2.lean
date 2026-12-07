-- Prove2me | solution 2 for BookProof.NavierStokesFlow.ThreeComponent.pairHop_amp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:44.062406+00:00
-- url     : https://prove2.me/submissions/98722635-e02d-43bc-9e41-3313135dc0bb

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.pairHop_amp
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i k : Fin 3) : (pairHop A c i k).amp = ampPair A i k := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
