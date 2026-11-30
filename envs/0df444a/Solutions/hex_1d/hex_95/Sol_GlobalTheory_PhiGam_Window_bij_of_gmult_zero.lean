-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.bij_of_gmult_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:00:33.902833+00:00
-- url     : https://prove2.me/submissions/de895c43-2b70-4563-9c8d-dd802c56d584

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.PhiGam.Window
theorem _root_.solution {k U : Type} [Field k] [AddCommGroup U] [Module k U] (T : Module.End k U)
    (P Q : Submodule k U) (hP : ∀ p ∈ P, T p ∈ P) (hQ : ∀ p ∈ Q, T p ∈ Q)
    [hfin : FiniteDimensional k (P.map Q.mkQ)] (x : k) (h : gmult T P Q x = 0) :
    (∀ p ∈ P, T p - x • p ∈ Q → p ∈ Q) ∧ ∀ y ∈ P, ∃ p ∈ P, y - (T p - x • p) ∈ Q := by
  have hinj : ∀ p ∈ P, T p - x • p ∈ Q → p ∈ Q := by
    intro p hp hq
    unfold gmult at h
    set P' := P ⊓ ⨆ m : ℕ, Q.comap ((T - algebraMap k (Module.End k U) x) ^ m) with hP'
    have hker : LinearMap.ker (Q.mkQ ∘ₗ P'.subtype) = Q.submoduleOf P' := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]; rfl
    have hle : LinearMap.range (Q.mkQ ∘ₗ P'.subtype) ≤ P.map Q.mkQ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      exact Submodule.map_mono inf_le_left
    haveI : FiniteDimensional k (LinearMap.range (Q.mkQ ∘ₗ P'.subtype)) :=
      Submodule.finiteDimensional_of_le hle
    haveI : FiniteDimensional k (↥P' ⧸ Q.submoduleOf P') := by
      rw [← hker]
      exact LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange _).symm
    have hsub : Subsingleton (↥P' ⧸ Q.submoduleOf P') := Module.finrank_zero_iff.mp h
    have hmem : p ∈ P' := by
      refine ⟨hp, ?_⟩
      refine Submodule.mem_iSup_of_mem 1 ?_
      simpa [Module.algebraMap_end_apply] using hq
    have : (Submodule.Quotient.mk (⟨p, hmem⟩ : P') : ↥P' ⧸ Q.submoduleOf P') = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero (Q.submoduleOf P')).mp this
  refine ⟨hinj, ?_⟩
  let S : U →ₗ[k] U := T - x • LinearMap.id
  have hS : ∀ p, S p = T p - x • p := fun p => rfl
  have hSQ : Q ≤ Q.comap S := fun p hp => by
    rw [Submodule.mem_comap, hS]; exact Q.sub_mem (hQ p hp) (Q.smul_mem _ hp)
  let Sq := Q.mapQ Q S hSQ
  have hSq : ∀ z ∈ P.map Q.mkQ, Sq z ∈ P.map Q.mkQ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨S p, P.sub_mem (hP p hp) (P.smul_mem _ hp), rfl⟩
  have hi : Function.Injective (Sq.restrict hSq) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, p, hp, rfl⟩ hz
    have h1 : Q.mkQ (S p) = 0 := congrArg Subtype.val hz
    have h2 : p ∈ Q := hinj p hp ((Submodule.Quotient.mk_eq_zero _).mp h1)
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr h2)
  have hs := LinearMap.injective_iff_surjective.mp hi
  intro y hy
  obtain ⟨⟨_, p, hp, rfl⟩, hz⟩ := hs ⟨Q.mkQ y, y, hy, rfl⟩
  have h1 : Q.mkQ (S p) = Q.mkQ y := congrArg Subtype.val hz
  exact ⟨p, hp, (Submodule.Quotient.eq _).mp h1.symm⟩
end GlobalTheory.PhiGam.Window
