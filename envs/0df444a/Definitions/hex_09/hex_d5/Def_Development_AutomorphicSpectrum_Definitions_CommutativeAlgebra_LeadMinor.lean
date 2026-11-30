-- Prove2me | Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
-- name    : Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:48.972147+00:00
-- url     : https://prove2.me/theorems/09d58cf9-207e-51dc-8f2d-041c8a887655
-- title:
--   Lead Minor
-- statement:
--   Definitions and structural lemmas for Lead Minor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/LeadMinor.lean

import Mathlib
import Definitions.hex_3e.hex_a5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsCompactUnitaryPointsAtPlaceFstMemCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
namespace HTChart
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  (D : HTChart A K c p R N Ω)
structure PullsBack {A' K' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K']
    {Ω' : Type} [AddCommGroup Ω'] [Module K' Ω'] [Module A' Ω'] [IsScalarTower A' K' Ω']
    [Module K Ω'] [IsScalarTower K K' Ω']
    (D' : HTChart A' K' c p R N Ω') (f : A →+* A') (ψ : Ω →ₗ[K] Ω') : Prop where
  comm : ∀ a : A, algebraMap A' K' (f a) = algebraMap K K' (algebraMap A K a)
  base : IsBaseChange K' ψ
  om_eq : D'.om = Submodule.span A' (ψ '' (D.om : Set Ω))
  lin : ∀ (a : 𝓞 E) (x : Ω), ψ (D.ρΩ a x) = D'.ρΩ a (ψ x)
  e_eq : D'.e = D.e
  h_eq : ∀ x, ∃ y ∈ D'.om, D'.h x = ψ (D.h x) + (p ^ R) • y
def IsFrame (σ : E →+* K) (m : ℕ)
    (i : Module.Dual A (D.omHT (σ.comp c.toRingHom)) →ₗ[A] (Fin N → A)) {j k : ℕ}
    (bW : Basis (Fin j) A (Module.Dual A (D.omHT (σ.comp c.toRingHom))))
    (bM : Basis (Fin k) A (D.omHT σ)) (g : Matrix (Fin N) (Fin j ⊕ Fin k) A) : Prop :=
  (∀ a, ∃ x' : Fin N → A, (fun l => g l (Sum.inl a)) = i (bW a) + ((p : A) ^ m) • x') ∧
  ∀ a, ∃ y ∈ D.omHT σ, D.q σ (fun l => g l (Sum.inr a)) = (bM a : Ω) + ((p : A) ^ m) • y
end HTChart
def leadMinor {B : Type} [CommRing B] {N : ℕ} (g : Matrix (Fin N) (Fin N) B) (i : ℕ) (hi : i ≤ N)
    (J : Fin i → Fin N) : B :=
  (g.submatrix J (Fin.castLE hi)).det
end GlobalTheory.CompanionTheory.Ar.HT


