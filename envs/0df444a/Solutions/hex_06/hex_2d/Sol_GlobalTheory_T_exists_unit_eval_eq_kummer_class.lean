-- Prove2me | solution 1 for GlobalTheory.T.exists_unit_eval_eq_kummer_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:32:05.536472+00:00
-- url     : https://prove2.me/submissions/1778f602-fa4e-45fe-9a0b-050c2a6db683

import Mathlib
import Definitions.hex_15.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitEvalEqKummerClass
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_50.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitEvalEqKummerClassStatement
import Theorems.hex_d1.hex_e4.Thm_GlobalTheory_KZ_ES_exists_un_eval_eq_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) → ∀ (l n : ℕ) [Fact l.Prime], ∀ a ∈ X.A l, ∃ f ∈ X.Un (l ^ n), AdicCompletion.eval (idl l) (X.Kl l) n a = X.cls l n f := by
  first | exact @GlobalTheory.KZ.ES.exists_un_eval_eq_cls | exact GlobalTheory.KZ.ES.exists_un_eval_eq_cls | (intros; apply GlobalTheory.KZ.ES.exists_un_eval_eq_cls <;> assumption)
end _root_.GlobalTheory.T
