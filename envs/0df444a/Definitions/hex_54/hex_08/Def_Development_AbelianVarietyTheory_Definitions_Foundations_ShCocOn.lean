-- Prove2me | Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:34:11.930876+00:00
-- url     : https://prove2.me/theorems/5408afd1-6c56-5e75-bdb4-e7849f71aa2e
-- title:
--   Sh Coc On
-- statement:
--   Definitions and structural lemmas for Sh Coc On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ShCocOn.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace GlobalTheory.KA
variable {Γ : Type*} [Group Γ] {R : Type*} [CommRing R]
def ShCoc {X : Type*} [Monoid X] (ρ : Γ → Matrix (Fin 2) (Fin 2) R) (κ : Γ →* X) (Y : Γ → X → Fin 2 → R) : Prop :=
  ∀ s t x, Y (s * t) x = Y s x + ρ s *ᵥ Y t (x * κ s)
def ShCocOn {X : Type*} [Monoid X] (H : Subgroup Γ) (ν : Γ → R) (κ : Γ →* X) (z : Γ → X → R) : Prop :=
  ∀ s ∈ H, ∀ t ∈ H, ∀ x, z (s * t) x = z s x + ν s * z t (x * κ s)
def push {X X' : Type*} [Fintype X'] [DecidableEq X] {M : Type*} [AddCommMonoid M] (π : X' → X) (Y : Γ → X' → M) :
    Γ → X → M :=
  fun s x => ∑ x' ∈ Finset.univ.filter (fun x' => π x' = x), Y s x'
def spec {X : Type*} [Fintype X] (η : X → R) (Y : Γ → X → Fin 2 → R) : Γ → Fin 2 → R :=
  fun s => ∑ x, η x • Y s x
end GlobalTheory.KA
end


