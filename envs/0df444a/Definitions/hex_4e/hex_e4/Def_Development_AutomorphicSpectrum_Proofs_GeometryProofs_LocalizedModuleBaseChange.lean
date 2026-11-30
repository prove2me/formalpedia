-- Prove2me | Definitions.hex_4e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T08:45:37.906629+00:00
-- url     : https://prove2.me/theorems/4ee47afd-f5d2-4b75-8e02-67d4dbae697d
-- title:
--   Localized Module Base Change
-- statement:
--   Definitions and structural lemmas for Localized Module Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizedModuleBaseChange.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.LocHom
variable {R : Type*} [CommRing R]
section retraction
variable {A P D : Type*} [CommRing A] [Algebra R A] [AddCommGroup P] [Module R P]
  [CommRing D] [Algebra R D] {n : ℕ}
noncomputable def coord (s : P →ₗ[R] (Fin n → A)) (ρ : A →ₐ[R] D) (k : Fin n) : P →ₗ[R] D :=
  ρ.toLinearMap ∘ₗ LinearMap.proj k ∘ₗ s
noncomputable def assemble (s : P →ₗ[R] (Fin n → A)) (ρ : A →ₐ[R] D) :
    (Fin n → D) →ₗ[R] (P →ₗ[R] D) where
  toFun v := ∑ k, v k • coord s ρ k
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum, smul_assoc]
def evalAt (D : Type*) [CommRing D] [Algebra R D] (b : Fin n → P) :
    (P →ₗ[R] D) →ₗ[R] (Fin n → D) where
  toFun φ k := φ (b k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end retraction
end GlobalTheory.CompanionTheory.LocHom


