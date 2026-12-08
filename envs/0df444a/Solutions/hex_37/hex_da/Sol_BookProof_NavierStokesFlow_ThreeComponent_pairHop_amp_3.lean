-- Prove2me | solution 3 for BookProof.NavierStokesFlow.ThreeComponent.pairHop_amp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:00.45947+00:00
-- url     : https://prove2.me/submissions/99a6b3bd-9692-4059-8fe9-8332c1354162

-- Generated from ChapterNavierStokesThreeComponent.lean — theorem BookProof.NavierStokesFlow.ThreeComponent.pairHop_amp
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
open scoped ENNReal
open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift
variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
theorem solution (i k : Fin 3) : (pairHop A c i k).amp = ampPair A i k := by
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
  | (try unfold pairHop; try unfold amp; try unfold ampPair; first | rfl | omega | ring | norm_num | simp_all | grind)
