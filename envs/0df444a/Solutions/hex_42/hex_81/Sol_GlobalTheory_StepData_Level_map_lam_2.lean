-- Prove2me | solution 2 for GlobalTheory.StepData.Level.map_lam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:10.07456+00:00
-- url     : https://prove2.me/submissions/e456b7f1-b2de-4c0d-9a78-aac044f5b807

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
theorem solution {G G' : Type*} [Group G] [Group G'] (φ : G ≃* G') (P : Level G) (h : (P.map φ).J) :
    (P.map φ).lam h = P.lam ⟨φ.symm h, h.2⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
