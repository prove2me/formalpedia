-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ToricBasis.exists_adapted_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:11.344226+00:00
-- url     : https://prove2.me/submissions/b7ad44fe-2cd4-4396-8203-fe620b6e1e06

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Theorems.hex_33.hex_63.Thm_GlobalTheory_CompanionTheory_ToricBasis_exists_isCompl_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ToricBasis
namespace GlobalTheory.CompanionTheory.ToricBasis
theorem _root_.solution {g : ℕ} (f : (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ)) :
    ∃ (r s : ℕ) (b : Module.Basis (Fin r ⊕ Fin s) ℤ (Fin g → ℤ)),
      (∀ k, f (b (Sum.inr k)) = 0) ∧
      ∀ x : Fin r → ℤ, f (∑ a, x a • b (Sum.inl a)) = 0 → x = 0 := by
  obtain ⟨M, hM⟩ := GlobalTheory.CompanionTheory.ToricBasis.exists_isCompl_ker f
  haveI : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  haveI : Module.Free ℤ (LinearMap.ker f) := Module.free_of_finite_type_torsion_free'
  obtain ⟨bM⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℤ M)) ℤ M) :=
    ⟨Module.finBasis ℤ M⟩
  obtain ⟨bK⟩ : Nonempty (Module.Basis (Fin (Module.finrank ℤ (LinearMap.ker f))) ℤ
      (LinearMap.ker f)) := ⟨Module.finBasis ℤ (LinearMap.ker f)⟩
  have hb : ∀ i, (bM.prod bK).map (Submodule.prodEquivOfIsCompl M (LinearMap.ker f) hM) i =
      ((bM.prod bK i).1 : Fin g → ℤ) + ((bM.prod bK i).2 : Fin g → ℤ) := fun i => by
    rw [Module.Basis.map_apply, Submodule.coe_prodEquivOfIsCompl']
  refine ⟨_, _, (bM.prod bK).map (Submodule.prodEquivOfIsCompl M (LinearMap.ker f) hM), ?_, ?_⟩
  · intro k
    rw [hb, Module.Basis.prod_apply]
    simp only [Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, ZeroMemClass.coe_zero,
      zero_add]
    exact LinearMap.mem_ker.mp (bK k).2
  · intro x hx
    have hinl : ∀ a, (bM.prod bK).map (Submodule.prodEquivOfIsCompl M (LinearMap.ker f) hM)
        (Sum.inl a) = (bM a : Fin g → ℤ) := fun a => by
      rw [hb, Module.Basis.prod_apply]
      simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, ZeroMemClass.coe_zero,
        add_zero]
    simp only [hinl] at hx
    have hmem : (∑ a, x a • (bM a : Fin g → ℤ)) ∈ M :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (bM a).2
    have h0 := Submodule.disjoint_def.mp hM.disjoint _ hmem (LinearMap.mem_ker.mpr hx)
    have h0' : ∑ a, x a • bM a = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa only [Submodule.coe_smul, ZeroMemClass.coe_zero] using h0
    funext a
    exact Fintype.linearIndependent_iff.mp bM.linearIndependent x h0' a
end GlobalTheory.CompanionTheory.ToricBasis
