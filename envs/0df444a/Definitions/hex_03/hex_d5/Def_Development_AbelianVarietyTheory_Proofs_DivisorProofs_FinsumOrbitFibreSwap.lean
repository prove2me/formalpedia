-- Prove2me | Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:10:20.488082+00:00
-- url     : https://prove2.me/theorems/03d50a5a-76fb-44f8-a141-3a2e5ca2b9d9
-- title:
--   Finsum Orbit Fibre Swap
-- statement:
--   Definitions and structural lemmas for Finsum Orbit Fibre Swap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumOrbitFibreSwap.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
namespace GlobalTheory
namespace OrbitFibre
open MulAction Function
variable {Γ A B J : Type} [Group Γ] [MulAction Γ A] [MulAction Γ B]
noncomputable def toOrbit (τ : J → B)
    (p : Σ j : J, orbitRel.Quotient (stabilizer Γ (τ j)) A) : orbitRel.Quotient Γ (A × B) :=
  Quotient.mk'' (Quotient.out p.2, τ p.1)
def liftW (Ψ : A → B → ℂ) (hΨ : ∀ (g : Γ) a b, Ψ (g • a) (g • b) = Ψ a b) :
    orbitRel.Quotient Γ (A × B) → ℂ :=
  Quotient.lift (fun p => Ψ p.1 p.2) (by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' : (a, b) ∈ orbit Γ (a', b') := h
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp h'
    rw [Prod.smul_mk, Prod.mk.injEq] at hg
    obtain ⟨h1, h2⟩ := hg
    simp only
    rw [← h1, ← h2, hΨ])
variable (Γ A B) in

def swapQ : orbitRel.Quotient Γ (B × A) ≃ orbitRel.Quotient Γ (A × B) :=
  Quotient.congr (Equiv.prodComm B A) (by
    rintro ⟨b, a⟩ ⟨b', a'⟩
    change (b, a) ∈ orbit Γ (b', a') ↔ (a, b) ∈ orbit Γ (a', b')
    simp only [mem_orbit_iff, Prod.smul_mk, Prod.mk.injEq]
    exact ⟨fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩, fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩⟩)
end OrbitFibre
end GlobalTheory


