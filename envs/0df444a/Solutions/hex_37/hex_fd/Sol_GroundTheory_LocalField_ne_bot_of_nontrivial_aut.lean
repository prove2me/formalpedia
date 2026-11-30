-- Prove2me | solution 1 for GroundTheory.LocalField.ne_bot_of_nontrivial_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:11:30.990048+00:00
-- url     : https://prove2.me/submissions/631772ae-d63f-415e-b511-829430884366

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
namespace GroundTheory.LocalField
theorem _root_.solution {F E : Type*} [Field F] [Field E] [Algebra F E]
    (M : IntermediateField F E) [FiniteDimensional F M] [IsGalois F M]
    (hM : Nontrivial (M ≃ₐ[F] M)) : M ≠ ⊥ := by
  rintro rfl
  have h1 : Nat.card ((⊥ : IntermediateField F E) ≃ₐ[F] (⊥ : IntermediateField F E)) = 1 := by
    rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot]
  have := Finite.one_lt_card_iff_nontrivial.mpr hM
  omega
end GroundTheory.LocalField
