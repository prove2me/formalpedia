-- Prove2me | solution 3 for BookProof.FockDegreesOfFreedom.NavierStokes.card_symPair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:52.239267+00:00
-- url     : https://prove2.me/submissions/95642528-45b3-4672-8d6e-09d592efad6b

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.NavierStokes.card_symPair
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.NavierStokes



open Fintype
theorem solution : Fintype.card SymPair = 6 := by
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
  | (try unfold Fintype.card; try unfold SymPair; first | rfl | omega | ring | norm_num | simp_all | grind)
