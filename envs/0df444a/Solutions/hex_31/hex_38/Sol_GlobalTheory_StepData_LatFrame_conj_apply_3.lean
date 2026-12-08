-- Prove2me | solution 3 for GlobalTheory.StepData.LatFrame.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:38.837913+00:00
-- url     : https://prove2.me/submissions/90b5cb1a-fbd8-4d50-bb25-a1221e750f6c

import Mathlib
import Definitions.hex_49.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSum
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.StepData
open GlobalTheory.SplitWeil GlobalTheory.RootEx
variable {k : Type*} [Field k]
variable {ι ι' Y Y' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']
open GlobalTheory.StepData.LatFrame
theorem solution (F : LatFrame k ι Y) (g : GL ι k) : F.conj g = F.bas * reGL F.ord g * F.bas⁻¹ := by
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
  | (try unfold F.conj; try unfold F.bas; try unfold reGL; first | rfl | simp_all | ring | omega | grind | aesop)
