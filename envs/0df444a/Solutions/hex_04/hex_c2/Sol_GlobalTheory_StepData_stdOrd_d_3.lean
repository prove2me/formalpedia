-- Prove2me | solution 3 for GlobalTheory.StepData.stdOrd_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:54:09.935211+00:00
-- url     : https://prove2.me/submissions/a2f84366-fdb0-4bcb-baca-e6d69000d7df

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
theorem solution (κ t : Type*) {l : ℕ} (j c : ℕ) (h : j + c = l) (p : Fin j × t) :
    stdOrd κ t j c h (.inr p) = .inl (.inr p) := by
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
  | (try unfold stdOrd; try unfold inr; try unfold inl; first | rfl | omega | ring | norm_num | simp_all | grind)
