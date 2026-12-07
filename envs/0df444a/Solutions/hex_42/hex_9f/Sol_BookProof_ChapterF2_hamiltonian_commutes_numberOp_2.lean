-- Prove2me | solution 2 for BookProof.ChapterF2.hamiltonian_commutes_numberOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:39.642572+00:00
-- url     : https://prove2.me/submissions/9444595a-3e9f-4dd0-9721-bf17267ed62b

-- Generated from ChapterF2.lean — theorem BookProof.ChapterF2.hamiltonian_commutes_numberOp
import Definitions.hex_5f.hex_b7.Def_ChapterF1
import Mathlib
import Definitions.hex_36.hex_3e.Def_ChapterF2
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_dd.hex_cc.Def_ChapterNavierStokesFullEsa
open BookProof.GhostField
open BookProof.NavierStokesFlow.FullEsa
open BookProof.NavierStokesFlow.FullEsa.NSFullData
open BookProof.ChapterF2


open Polynomial Finset
open scoped BigOperators


open BookProof.ChapterF1

noncomputable section
theorem solution :
    hamiltonian ∘ₗ numberOp = numberOp ∘ₗ hamiltonian := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
