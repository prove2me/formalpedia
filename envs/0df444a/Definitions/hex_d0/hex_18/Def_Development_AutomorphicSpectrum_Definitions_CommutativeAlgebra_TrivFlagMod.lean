-- Prove2me | Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
-- name    : Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:42.526627+00:00
-- url     : https://prove2.me/theorems/d0183b00-bf96-5464-b300-2a7feaa92a4c
-- title:
--   Triv Flag Mod
-- statement:
--   Definitions and structural lemmas for Triv Flag Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TrivFlagMod.lean

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.Num
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable (o : Type*) [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]
def IsLatFamily (x : (Σ k, ι k) → Ω) (Γ : (∀ k, ι k) → AddSubgroup V) : Prop :=
  (∀ s, mseg x s ≠ 0 → ∀ a ∈ chartRing o (mseg x) s, ∀ v ∈ Γ s, a • v ∈ Γ s) ∧
  ∀ s t, mseg x s ≠ 0 → mseg x t ≠ 0 → ∀ v ∈ Γ s, ∃ m : ℕ, (mseg x s / mseg x t) ^ m • v ∈ Γ t
def IsQuotHom (x : (Σ k, ι k) → Ω) (A A' : (∀ k, ι k) → AddSubgroup V)
    (B B' : (∀ k, ι k) → AddSubgroup V₁) (Γ : (∀ k, ι k) → AddSubgroup (V × V₁)) : Prop :=
  IsLatFamily o x Γ ∧ ∀ s, mseg x s ≠ 0 →
    (∀ v w, (v, w) ∈ Γ s → v ∈ A s ∧ w ∈ B s) ∧ (∀ v ∈ A s, ∃ w, (v, w) ∈ Γ s) ∧
    (∀ w, (0, w) ∈ Γ s ↔ w ∈ B' s) ∧ (∀ v ∈ A' s, (v, 0) ∈ Γ s)
def QuotEquiv (x : (Σ k, ι k) → Ω) (A A' : (∀ k, ι k) → AddSubgroup V)
    (B B' : (∀ k, ι k) → AddSubgroup V₁) : Prop :=
  ∃ Γ, IsQuotHom o x A A' B B' Γ ∧ ∀ s, mseg x s ≠ 0 →
    (∀ v, (v, 0) ∈ Γ s → v ∈ A' s) ∧ (∀ w ∈ B s, ∃ v, (v, w) ∈ Γ s)
def QuotExact (x : (Σ k, ι k) → Ω) (A A' : (∀ k, ι k) → AddSubgroup V)
    (B B' : (∀ k, ι k) → AddSubgroup V₁) (C C' : (∀ k, ι k) → AddSubgroup V₂) : Prop :=
  ∃ Γ Δ, IsQuotHom o x A A' B B' Γ ∧ IsQuotHom o x B B' C C' Δ ∧ ∀ s, mseg x s ≠ 0 →
    (∀ v, (v, 0) ∈ Γ s → v ∈ A' s) ∧ (∀ c ∈ C s, ∃ b, (b, c) ∈ Δ s) ∧
    (∀ b, (b, 0) ∈ Δ s ↔ ∃ a, (a, b) ∈ Γ s)
def IsScaled (x : (Σ k, ι k) → Ω) (c : Ω) (A A' : (∀ k, ι k) → AddSubgroup V) : Prop :=
  ∀ s, mseg x s ≠ 0 → ∀ v, v ∈ A' s ↔ ∃ e ∈ A s, v = c • e
def IsLine (x : (Σ k, ι k) → Ω) (u : Ω) (a : K → ℤ) (A : (∀ k, ι k) → AddSubgroup Ω) : Prop :=
  ∀ s, mseg x s ≠ 0 → ∀ v, v ∈ A s ↔ ∃ r ∈ chartRing o (mseg x) s, v = r * (u * chartMon x s a)
def IsDualLat (x : (Σ k, ι k) → Ω) (β : V →ₗ[Ω] V₁ →ₗ[Ω] Ω) (A : (∀ k, ι k) → AddSubgroup V)
    (B : (∀ k, ι k) → AddSubgroup V₁) : Prop :=
  Function.Bijective β.flip ∧
    ∀ s, mseg x s ≠ 0 → ∀ w, w ∈ B s ↔ ∀ v ∈ A s, β v w ∈ chartRing o (mseg x) s
def TrivFlagMod (ϖ : o) (x : (Σ k, ι k) → Ω) (N : ℕ) (b : Fin N → K → ℤ) : Prop :=
  ∃ g : (∀ k, ι k) → Matrix (Fin N) (Fin N) Ω,
    (∀ s, mseg x s ≠ 0 → (∀ i j, g s i j ∈ chartRing o (mseg x) s) ∧
      ∃ h ∈ chartRing o (mseg x) s, ∃ r ∈ chartRing o (mseg x) s,
        (g s).det * h = 1 + algebraMap o Ω ϖ * r) ∧
    ∀ s t, mseg x s ≠ 0 → mseg x t ≠ 0 → ∃ (m : ℕ) (U Z : Matrix (Fin N) (Fin N) Ω),
      (∀ i j, U i j ∈ chartRing o (mseg x) t) ∧ (∀ i j, Z i j ∈ chartRing o (mseg x) t) ∧
      (∀ i j, j < i → U i j = 0) ∧
      (∀ i, U i i = (mseg x s / mseg x t) ^ m * (chartMon x s (b i) / chartMon x t (b i))) ∧
      (∀ i j, (mseg x s / mseg x t) ^ m * g s i j ∈ chartRing o (mseg x) t) ∧
      (mseg x s / mseg x t) ^ m • g s = g t * U + algebraMap o Ω ϖ • Z
end GlobalTheory.CompanionTheory.Ar.Num


