-- Prove2me | Definitions.hex_91.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_MuRange
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalDescent_GLDenseRanges_MuRange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:04:49.427175+00:00
-- url     : https://prove2.me/theorems/9191935a-cf43-58e3-9db9-e84a7c20e3a7
-- title:
--   Mu Range
-- statement:
--   Definitions and structural lemmas for Mu Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalDescent/GLDenseRanges/MuRange.lean

import Definitions.hex_4c.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CmpPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial TensorProduct UpperTheory.V.Alg UpperTheory.V.J
namespace UpperTheory.V.Z.Desc.V0
section
variable {O Λ B K : Type} [CommRing O] [CommRing Λ] [CommRing B] [Field K] [Algebra O Λ] [Algebra O B] [Algebra O K]
  (lam : Λ →ₐ[O] B) (M : Type) [AddCommGroup M] [Module B M] [Module Λ M] (hs : ∀ (a : Λ) (m : M), a • m = lam a • m)
def muE (e : Module.End Λ M) (x : B →ₐ[O] K) : ℕ :=
  letI : Algebra Λ K := (x.comp lam).toRingHom.toAlgebra
  Module.finrank K ↥((⨅ a : B, Module.End.maxGenEigenspace ((actL lam M hs a).baseChange K) (x a)) ⊓
    Module.End.eigenspace (e.baseChange K) 1)
variable (B) {M} in

def Idem (e : Module.End Λ M) : Prop := e * e = e ∧ ∀ (b : B) (m : M), e (b • m) = b • e m
end
def UnrAlgW : Prop :=
  ∀ (O Λ B K : Type) [CommRing O] [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ] [CharZero Λ] [CommRing B]
    [Field K] [CharZero K] [IsAlgClosed K] [Algebra O Λ] [Algebra O B] [Algebra O K] (lam : Λ →ₐ[O] B) (J : Ideal B) (M : Type)
    [AddCommGroup M] [Module B M] [Module Λ M] (h : Dat lam J M) (x : B →ₐ[O] K), J ≤ RingHom.ker x →
    ∀ (𝒢 : Set (B →ₐ[O] K)) (b₀ : B), x b₀ ≠ 0 → (∀ a : B, (∀ y ∈ 𝒢, y a = 0) → a * b₀ ∈ J) →
    (∀ y ∈ 𝒢, J ≤ RingHom.ker y ∧ mu lam M h.hs x ≤ mu lam M h.hs y) →
    ∀ δ ∈ PtDer x K, (∀ a ∈ J, δ a = 0) → (∀ c, δ (lam c) = 0) → δ = 0
def MuRange : Prop :=
  ∀ (O Λ B K : Type) [CommRing O] [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [CommRing B] [Field K] [Algebra O Λ] [Algebra O B]
    [Algebra O K] (lam : Λ →ₐ[O] B) (J : Ideal B) (M : Type) [AddCommGroup M] [Module B M] [Module Λ M] (h : Dat lam J M)
    (e : Module.End Λ M), Idem B e →
    ∃ (J' : Ideal B) (M' : Type) (_ : AddCommGroup M') (_ : Module B M') (_ : Module Λ M') (h' : Dat lam J' M'), J ≤ J' ∧
      ∀ y : B →ₐ[O] K, mu lam M' h'.hs y = muE lam M h.hs e y ∧ (1 ≤ muE lam M h.hs e y → J' ≤ RingHom.ker y)
def UnrAlgE : Prop :=
  ∀ (O Λ B K : Type) [CommRing O] [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ] [CharZero Λ]
    [CommRing B] [Field K] [CharZero K] [IsAlgClosed K] [Algebra O Λ] [Algebra O B] [Algebra O K] (lam : Λ →ₐ[O] B) (J : Ideal B)
    (M : Type) [AddCommGroup M] [Module B M] [Module Λ M] (h : Dat lam J M) (e : Module.End Λ M), Idem B e → ∀ x : B →ₐ[O] K,
    ∀ (𝒢 : Set (B →ₐ[O] K)) (b₀ : B), x b₀ ≠ 0 → (∀ a : B, (∀ y ∈ 𝒢, y a = 0) → a ∈ J) → 1 ≤ muE lam M h.hs e x →
    (∀ y ∈ 𝒢, y b₀ ≠ 0 → muE lam M h.hs e x ≤ muE lam M h.hs e y) →
    ∀ δ ∈ PtDer x K, (∀ a ∈ J, δ a = 0) → (∀ c, δ (lam c) = 0) → δ = 0
end UpperTheory.V.Z.Desc.V0


