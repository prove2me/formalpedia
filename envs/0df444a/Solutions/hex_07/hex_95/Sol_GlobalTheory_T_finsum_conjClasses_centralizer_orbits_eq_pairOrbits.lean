-- Prove2me | solution 1 for GlobalTheory.T.finsum_conjClasses_centralizer_orbits_eq_pairOrbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:42:47.151039+00:00
-- url     : https://prove2.me/submissions/c24f34f6-a459-487d-b450-fea55f3dee93

import Mathlib
import Definitions.hex_1b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumConjClassesCentralizerOrbitsEqPairOrbits
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_88.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitRelFibredEquivariantStatement
import Definitions.hex_fe.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMassStatement
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTermStatement
import Definitions.hex_a8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumConjClassesCentralizerOrbitsEqPairOrbitsStatement
import Theorems.hex_ef.hex_fc.Thm_GlobalTheory_OrbitUnfold_finsum_conjClasses_centralizer_orbits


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
theorem _root_.solution : ∀ {Γ Y : Type} [Group Γ] [MulAction Γ Y] (F : Y → Γ → ℂ), (∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ) → (∀ y : Y, (MulAction.stabilizer Γ y : Set Γ).Finite) → (∀ y : Y, (Function.support (F y)).Finite) → {o : MulAction.orbitRel.Quotient Γ Y | ∃ γ, F (Quotient.out o) γ ≠ 0}.Finite → ∑ᶠ c : ConjClasses Γ, ∑ᶠ o : MulAction.orbitRel.Quotient (Subgroup.centralizer {Quotient.out c}) Y, ((Nat.card (MulAction.stabilizer Γ (Quotient.out o) ⊓ Subgroup.centralizer {Quotient.out c} : Subgroup Γ) : ℕ) : ℂ)⁻¹ * F (Quotient.out o) (Quotient.out c) = pairSum F := by
  first | exact @GlobalTheory.OrbitUnfold.finsum_conjClasses_centralizer_orbits | exact GlobalTheory.OrbitUnfold.finsum_conjClasses_centralizer_orbits | (intros; apply GlobalTheory.OrbitUnfold.finsum_conjClasses_centralizer_orbits <;> assumption)
end _root_.GlobalTheory.T
