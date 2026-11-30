-- Prove2me | Definitions.hex_1b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumConjClassesCentralizerOrbitsEqPairOrbits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumConjClassesCentralizerOrbitsEqPairOrbits
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:07:39.485249+00:00
-- url     : https://prove2.me/theorems/1b9033f5-4020-534f-ab9b-0eb837aa2fd9
-- title:
--   Finsum Conj Classes Centralizer Orbits Eq Pair Orbits
-- statement:
--   Definitions and structural lemmas for Finsum Conj Classes Centralizer Orbits Eq Pair Orbits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumConjClassesCentralizerOrbitsEqPairOrbits.lean

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_88.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitRelFibredEquivariantStatement
import Definitions.hex_fe.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMassStatement
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTermStatement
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
namespace GlobalTheory.OrbitUnfold
def conjClassesEquivOrbits (Γ : Type) [Group Γ] :
    ConjClasses Γ ≃ MulAction.orbitRel.Quotient Γ (ConjSelf Γ) :=
  Quotient.congr (⟨of, val, fun _ => rfl, fun _ => rfl⟩ : Γ ≃ ConjSelf Γ) (by
    intro a b
    show IsConj a b ↔ of a ∈ MulAction.orbit Γ (of b)
    rw [isConj_comm, isConj_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, congrArg of hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, congrArg val hc⟩)
end GlobalTheory.OrbitUnfold


