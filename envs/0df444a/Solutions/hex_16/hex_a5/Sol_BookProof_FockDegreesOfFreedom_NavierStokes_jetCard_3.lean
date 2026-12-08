-- Prove2me | solution 3 for BookProof.FockDegreesOfFreedom.NavierStokes.jetCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:12:48.761353+00:00
-- url     : https://prove2.me/submissions/ed8ed86a-e8dd-4941-b3ed-082413ce20ff

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.NavierStokes.jetCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.NavierStokes



open Fintype
theorem solution : Fintype.card Jet = 33 := by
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
  | (try unfold Fintype.card; try unfold Jet; first | rfl | omega | ring | norm_num | simp_all | grind)
