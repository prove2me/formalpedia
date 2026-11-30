-- Prove2me | solution 1 for GlobalTheory.OrbitUnfold.conjClassesEquivOrbits_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:18:16.441156+00:00
-- url     : https://prove2.me/submissions/577e7adb-9f26-4f6e-8803-71ac58a0ffa3

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_88.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitRelFibredEquivariantStatement
import Definitions.hex_fe.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMassStatement
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTermStatement
import Definitions.hex_1b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumConjClassesCentralizerOrbitsEqPairOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.OrbitUnfold GlobalTheory.OrbitUnfold.ConjSelf
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
namespace GlobalTheory.OrbitUnfold
theorem _root_.solution {Γ : Type} [Group Γ] (γ : Γ) :
    conjClassesEquivOrbits Γ (Quotient.mk (IsConj.setoid Γ) γ) =
      Quotient.mk (MulAction.orbitRel Γ (ConjSelf Γ)) (of γ) := rfl
end GlobalTheory.OrbitUnfold
