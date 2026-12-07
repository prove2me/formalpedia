-- Prove2me | solution 2 for BookProof.FriedrichsExtension.FormDom.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:30.194076+00:00
-- url     : https://prove2.me/submissions/feebb3de-9f4b-4ba1-bf77-c6f5edf30212

-- Generated from ChapterFriedrichsExtension.lean — theorem BookProof.FriedrichsExtension.FormDom.incl_apply
import Mathlib
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem solution {P : PosSymOp F} (x : FormDom P) : incl P x = toAmbient x := by 
  rfl
