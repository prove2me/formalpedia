-- Prove2me | Definitions.hex_e8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfGroupDeterm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbedsInRegularRepresentationCopiesOfGroupDeterm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:57:45.17726+00:00
-- url     : https://prove2.me/theorems/e8976030-90d5-4068-a3a3-2f69c3493d9f
-- title:
--   Embeds In Regular Representation Copies Of Group Determ
-- statement:
--   Definitions and structural lemmas for Embeds In Regular Representation Copies Of Group Determ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbedsInRegularRepresentationCopiesOfGroupDeterm.lean

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_a7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceEquivariantAndInjectiveOfGroupDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
namespace GlobalTheory.RegEmbed
variable {K Γ R : Type} [Field K] [Group Γ] [CommRing R] [Algebra K R]
  (act : Γ →* (R →ₐ[K] R)) (H : Subgroup Γ) [Fintype H]
def invIn (V₁ : Submodule K R) : Submodule K R where
  carrier := {x | x ∈ V₁ ∧ ∀ h : H, act h x = x}
  add_mem' := fun ha hb => ⟨V₁.add_mem ha.1 hb.1, fun h => by rw [map_add, ha.2, hb.2]⟩
  zero_mem' := ⟨V₁.zero_mem, fun h => map_zero _⟩
  smul_mem' := fun c x hx => ⟨V₁.smul_mem c hx.1, fun h => by rw [map_smul, hx.2]⟩
def trL : R →ₗ[K] R := ∑ g : H, (act g).toLinearMap
end GlobalTheory.RegEmbed
namespace GlobalTheory.BadCount
end GlobalTheory.BadCount


