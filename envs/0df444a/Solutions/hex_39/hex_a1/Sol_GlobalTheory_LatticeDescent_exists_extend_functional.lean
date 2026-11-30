-- Prove2me | solution 1 for GlobalTheory.LatticeDescent.exists_extend_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:50.834821+00:00
-- url     : https://prove2.me/submissions/6a0ddb9c-cf9f-44c1-94a5-217919863978

import Mathlib
import Definitions.hex_6c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMapMemSpanIntegralClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory
open GlobalTheory.LatticeDescent
namespace GlobalTheory.LatticeDescent
theorem _root_.solution {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] {n : ℕ} (P : Submodule A (Fin n → K))
    (hP : Submodule.span K (P : Set (Fin n → K)) = ⊤) (ψ : P →ₗ[A] A) :
    ∃ φ : (Fin n → K) →ₗ[K] K, ∀ x : P, φ x = algebraMap A K (ψ x) := by
  haveI : IsLocalizedModule A⁰ P.subtype := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [Module.End.isUnit_iff]
      have ha0 : algebraMap A K (a : A) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
      have e : ⇑(algebraMap A (Module.End A (Fin n → K)) a) =
          fun v => algebraMap A K (a : A) • v := by
        funext v
        exact (algebraMap_smul K (a : A) v).symm
      rw [e]
      exact MulAction.bijective (Units.mk0 _ ha0)
    · intro y
      have hy : y ∈ Submodule.span K (P : Set (Fin n → K)) := hP ▸ Submodule.mem_top
      obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span A⁰ K _ y hy
      rw [Submodule.span_eq] at ht
      exact ⟨(⟨_, ht⟩, t), rfl⟩
    · intro x y hxy
      exact ⟨1, by rw [Subtype.ext hxy]⟩
  let g : P →ₗ[A] K := Algebra.linearMap A K ∘ₗ ψ
  have hu : ∀ a : A⁰, IsUnit (algebraMap A (Module.End A K) a) :=
    fun a => IsLocalizedModule.map_units (S := A⁰) (Algebra.linearMap A K) a
  refine ⟨(IsLocalizedModule.lift A⁰ P.subtype g hu).extendScalarsOfIsLocalization A⁰ K,
    fun x => ?_⟩
  exact IsLocalizedModule.lift_apply A⁰ P.subtype g hu x
end GlobalTheory.LatticeDescent
