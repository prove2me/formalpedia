-- Prove2me | solution 2 for BookProof.FockDegreesOfFreedom.NavierStokes.card_symPair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:48.714084+00:00
-- url     : https://prove2.me/submissions/c1bbfa0b-1829-4662-964f-3446f4fe5bc5

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.NavierStokes.card_symPair
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.NavierStokes



open Fintype
theorem solution : Fintype.card SymPair = 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
