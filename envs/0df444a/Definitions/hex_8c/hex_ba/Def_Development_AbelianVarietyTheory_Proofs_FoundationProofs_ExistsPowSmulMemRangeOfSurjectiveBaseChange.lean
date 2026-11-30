-- Prove2me | Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:24:07.435628+00:00
-- url     : https://prove2.me/theorems/8cbaad22-3c19-5f20-bb9b-928abd9b4669
-- title:
--   Exists Pow Smul Mem Range Of Surjective Base Change
-- statement:
--   Definitions and structural lemmas for Exists Pow Smul Mem Range Of Surjective Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
namespace GlobalTheory
namespace GenericFreeness
section Basic
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]
def IsBasisAway (a : R) (P Q : Submodule R M) (s : Set M) : Prop :=
  s ⊆ Q ∧ LinearIndepOn R P.mkQ s ∧ ∀ m ∈ Q, ∃ n : ℕ, a ^ n • m ∈ P ⊔ span R s
def HasBasisAway (a : R) (P Q : Submodule R M) : Prop :=
  ∃ s : Set M, IsBasisAway a P Q s
theorem HasBasisAway.map {a : R} (φ : X →ₗ[R] M) (P : Submodule R M)
    (h : HasBasisAway a (P.comap φ) ⊤) : HasBasisAway a P (P ⊔ LinearMap.range φ) := by
  obtain ⟨s, -, h2, h3⟩ := h
  refine ⟨φ '' s, ?_, ?_, fun m hm => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact mem_sup_right ⟨x, rfl⟩
  · apply LinearIndepOn.image_of_comp
    have hinj : LinearMap.ker (mapQ (P.comap φ) P φ le_rfl) = ⊥ := by
      rw [mapQ, ker_liftQ_eq_bot]
      rw [LinearMap.ker_comp, ker_mkQ]
    exact LinearIndependent.map' h2 _ hinj
  · obtain ⟨p, hp, _, ⟨x, rfl⟩, rfl⟩ := mem_sup.1 hm
    obtain ⟨n, hn⟩ := h3 x trivial
    obtain ⟨q, hq, y, hy, e⟩ := mem_sup.1 hn
    refine ⟨n, ?_⟩
    rw [smul_add, ← map_smul, ← e, map_add, ← add_assoc]
    refine add_mem_sup (add_mem (smul_mem _ _ hp) hq) ?_
    rw [← map_span]
    exact mem_map_of_mem hy
end Basic
section Step
variable {R : Type*} [CommRing R] {T : Type*} [CommRing T] [Algebra R T]
  {M : Type*} [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]
noncomputable def powerChain (t : Module.End T M) (N : Submodule T M) : ℕ → Submodule T M
  | 0 => N
  | d + 1 => powerChain t N d ⊔ N.map (t ^ (d + 1))
end Step
section Main
universe u v
variable (R : Type*) [CommRing R] [IsDomain R] (A : Type*) [CommRing A] [Algebra R A]
def QuotientsFreeAway (T : Type u) [CommRing T] [Algebra A T] : Prop :=
  ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module A M] [Module T M] [IsScalarTower R A M]
    [IsScalarTower A T M] [Module.Finite T M] (N : Submodule A M), N.FG →
    ∃ a : R, a ≠ 0 ∧ HasBasisAway a (N.restrictScalars R) ⊤
variable {R A}
end Main
section BaseChange
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
end BaseChange
section Quotient
universe v
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R}
end Quotient
end GenericFreeness
open GenericFreeness
section Chain
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
end Chain
section Statements
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R} {A₀ : Type*} [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
  {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A)
end Statements
end GlobalTheory


