-- Prove2me | solution 3 for BookProof.FriedrichsExtension.FormDom.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:21.590483+00:00
-- url     : https://prove2.me/submissions/374976bf-c766-4635-89f0-bf7ff2f48902

-- Generated from ChapterFriedrichsExtension.lean — theorem BookProof.FriedrichsExtension.FormDom.incl_apply
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution {P : PosSymOp F} (x : FormDom P) : incl P x = toAmbient x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold incl; try unfold toAmbient; first | rfl | simp_all | ring | omega | grind | aesop)
