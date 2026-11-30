-- Prove2me | solution 1 for GlobalTheory.T.finite_support_stabilizerWeightedPairTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:11:34.435901+00:00
-- url     : https://prove2.me/submissions/04235fb3-aaf1-4c4b-a8e8-5b3aa2095638

import Mathlib
import Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTerm
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTermStatement
import Theorems.hex_6a.hex_5e.Thm_GlobalTheory_OrbitUnfold_finite_support_pairTerm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.OrbitUnfold GlobalTheory.OrbitUnfold.ConjSelf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Γ Y : Type} [Group Γ] [MulAction Γ Y] (F : Y → Γ → ℂ), (∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ) → (∀ y : Y, (Function.support (F y)).Finite) → {o : MulAction.orbitRel.Quotient Γ Y | ∃ γ, F (Quotient.out o) γ ≠ 0}.Finite → (Function.support (fun o : MulAction.orbitRel.Quotient Γ (Y × ConjSelf Γ) => pairTerm F (Quotient.out o))).Finite := by
  first | exact @GlobalTheory.OrbitUnfold.finite_support_pairTerm | exact GlobalTheory.OrbitUnfold.finite_support_pairTerm | (intros; apply GlobalTheory.OrbitUnfold.finite_support_pairTerm <;> assumption)
end _root_.GlobalTheory.T
