-- Prove2me | solution 1 for Formalism.IndefR.NX.isDCSys_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:37:40.909406+00:00
-- url     : https://prove2.me/submissions/73282685-e20d-43ec-a716-d43d16c8cccc

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {G : Type} [Group G]
namespace Formalism.IndefR.NX
theorem _root_.solution {K : Subgroup G} {α : G} {R : Finset G} (h : IsDCSys K α R) :
    (∀ γ ∈ R, ∃ k₁ ∈ K, ∃ k₂ ∈ K, γ = k₁ * α * k₂) ∧
    ∀ x : G, (∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * α * k₂) ↔ ∃! γ, γ ∈ R ∧ γ⁻¹ * x ∈ K := by
  refine ⟨fun γ hγ => DoubleCoset.mem_doubleCoset.1 (h.1 γ hγ), fun x => ⟨fun hx => h.2 x
    (DoubleCoset.mem_doubleCoset.2 hx), fun ⟨γ, ⟨hγ, hx⟩, _⟩ => ?_⟩⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := DoubleCoset.mem_doubleCoset.1 (h.1 γ hγ)
  refine ⟨k₁, hk₁, k₂ * (γ⁻¹ * x), K.mul_mem hk₂ hx, ?_⟩
  rw [← mul_assoc, ← e, mul_inv_cancel_left]
end Formalism.IndefR.NX
