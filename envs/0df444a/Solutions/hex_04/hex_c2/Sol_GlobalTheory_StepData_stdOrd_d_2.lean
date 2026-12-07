-- Prove2me | solution 2 for GlobalTheory.StepData.stdOrd_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:10:11.42071+00:00
-- url     : https://prove2.me/submissions/a67c5bc6-e23e-4d89-a5ce-884cc3daac39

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
