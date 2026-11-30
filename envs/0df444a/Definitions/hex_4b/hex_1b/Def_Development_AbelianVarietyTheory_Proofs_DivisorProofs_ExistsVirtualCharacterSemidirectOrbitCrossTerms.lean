-- Prove2me | Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:59:42.822117+00:00
-- url     : https://prove2.me/theorems/4b1b4828-40a9-40f8-ba84-1146df122c87
-- title:
--   Exists Virtual Character Semidirect Orbit Cross Terms
-- statement:
--   Definitions and structural lemmas for Exists Virtual Character Semidirect Orbit Cross Terms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVirtualCharacterSemidirectOrbitCrossTerms.lean

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
namespace GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]
def crossTerm (φ : Γ →* MulAut G) (a b : G → ℂ) (S : Finset Γ) (g : G) : ℂ :=
  ∏ t : Γ, if t ∈ S then a (φ t⁻¹ g) else b (φ t⁻¹ g)
end GlobalTheory.CrossOrbit
namespace GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]
end GlobalTheory.CrossOrbit
namespace GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ]
def sdEquiv (φ : Γ →* MulAut G) : G ⋊[φ] Γ ≃ G × Γ :=
  ⟨fun x => (x.left, x.right), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
end GlobalTheory.CrossOrbit
namespace GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ]
def inlEquiv (φ : Γ →* MulAut G) : G ≃* (inl : G →* G ⋊[φ] Γ).range :=
  MonoidHom.ofInjective inl_injective
end GlobalTheory.CrossOrbit
namespace GlobalTheory.CrossOrbit
end GlobalTheory.CrossOrbit


