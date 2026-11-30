-- Prove2me | Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
-- name    : GroundTheory_LocalFields_ArtinConductor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:35:20.24609+00:00
-- url     : https://prove2.me/theorems/c1b6ef0b-c058-50ad-b9f2-8973a0971af9
-- title:
--   Artin Conductor
-- statement:
--   Definitions and structural lemmas for Artin Conductor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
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
namespace GroundTheory.LocalField
open ValuativeRel Module Representation
section Codim
variable {H V : Type*} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
end Codim
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
section Count
end Count
variable (K L) in
open Classical in

def artinCharacter (σ : L ≃ₐ[K] L) : ℤ :=
  if σ = 1 then
    ((residueDegree K L * ∑ τ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (lowerIndex K L τ).toNat : ℕ) : ℤ)
  else -((residueDegree K L * (lowerIndex K L σ).toNat : ℕ) : ℤ)
section Conductor
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
def artinConductor (ρ : Representation ℂ (L ≃ₐ[K] L) V) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L i) / Nat.card (lowerRamificationGroup K L 0) : ℚ) *
    ((finrank ℂ V - finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L i).subtype)) : ℕ) : ℚ)
variable (K L) in

def charArtinConductor (χ : (L ≃ₐ[K] L) → ℂ) : ℂ :=
  (Nat.card (L ≃ₐ[K] L) : ℂ)⁻¹ * ∑ σ : L ≃ₐ[K] L, χ σ * artinCharacter K L σ
end Conductor
section Discriminant
variable [IsGalois K L]
end Discriminant
section Regular
variable {G : Type*} [Group G] [Fintype G]
end Regular
section RegularConductor
variable [IsGalois K L]
end RegularConductor
section Swan
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
def swanConductor (ρ : Representation ℂ (L ≃ₐ[K] L) V) : ℚ :=
  ∑ᶠ i : ℕ, (Nat.card (lowerRamificationGroup K L ((i + 1 : ℕ) : ℤ)) /
      Nat.card (lowerRamificationGroup K L 0) : ℚ) *
    ((finrank ℂ V -
      finrank ℂ (invariants (ρ.comp (lowerRamificationGroup K L ((i + 1 : ℕ) : ℤ)).subtype)) : ℕ) : ℚ)
variable (K L) in
open Classical in

def swanCharacter (σ : L ≃ₐ[K] L) : ℤ :=
  artinCharacter K L σ - ((if σ = 1 then (Nat.card (L ≃ₐ[K] L) : ℤ) else 0) -
    (if σ ∈ lowerRamificationGroup K L 0 then (residueDegree K L : ℤ) else 0))
variable (K L) in

def charSwanConductor (χ : (L ≃ₐ[K] L) → ℂ) : ℂ :=
  (Nat.card (L ≃ₐ[K] L) : ℂ)⁻¹ * ∑ σ : L ≃ₐ[K] L, χ σ * swanCharacter K L σ
end Swan
end GroundTheory.LocalField


