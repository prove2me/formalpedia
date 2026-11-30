-- Prove2me | solution 1 for Nikodym.LowerBound.ker_factor_inf_map_eq_map_mulLeft
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:43:45.46606+00:00
-- url     : https://prove2.me/submissions/6b5bd6de-17f4-42c0-83ee-1afcd619b794

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Theorems.hex_7a.hex_28.Thm_P2M_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous__2bb00deb9aae


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {Q : Ideal (MvPolynomial σ K)}
    (hQ : Q.IsHomogeneous (homogeneousSubmodule σ K)) {G : MvPolynomial σ K} {e : ℕ}
    (hG : G.IsHomogeneous e) {t : ℕ} (ht : e ≤ t) :
    LinearMap.ker (Ideal.Quotient.factorₐ K (le_sup_left : Q ≤ Q ⊔ Ideal.span {G})).toLinearMap ⊓
        (homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K Q).toLinearMap =
      ((homogeneousSubmodule σ K (t - e)).map (Ideal.Quotient.mkₐ K Q).toLinearMap).map
        (LinearMap.mulLeft K (Ideal.Quotient.mk Q G)) := by
  have hf : ∀ F : MvPolynomial σ K,
      Ideal.Quotient.factorₐ K (le_sup_left : Q ≤ Q ⊔ Ideal.span {G}) (Ideal.Quotient.mk Q F) =
        Ideal.Quotient.mk (Q ⊔ Ideal.span {G}) F := fun F ↦ by
    rw [Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]
  ext x
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk, LinearMap.mulLeft_apply, mem_homogeneousSubmodule]
  constructor
  · rintro ⟨hx, F, hF, rfl⟩
    rw [hf, Ideal.Quotient.eq_zero_iff_mem] at hx
    obtain ⟨q, hq, z, hz, hFqz⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hcomp : homogeneousComponent t (u * G) = homogeneousComponent (t - e) u * G := by
      have h := homogeneousComponent_mul_of_isHomogeneous' hG (t - e) u
      rwa [Nat.sub_add_cancel ht] at h
    have hFeq : F = homogeneousComponent t q + homogeneousComponent (t - e) u * G := by
      rw [← hcomp, ← map_add, hFqz, homogeneousComponent_eq_self hF]
    refine ⟨Ideal.Quotient.mk Q (homogeneousComponent (t - e) u),
      ⟨homogeneousComponent (t - e) u, homogeneousComponent_isHomogeneous _ _, rfl⟩, ?_⟩
    rw [hFeq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hQ hq t),
      zero_add, map_mul, mul_comm]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨?_, G * u, ?_, map_mul _ _ _⟩
    · rw [← map_mul, hf, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right u _ (Ideal.mem_span_singleton_self G))
    · have h := hG.mul hu
      rwa [Nat.add_sub_cancel' ht] at h
end Nikodym.LowerBound
