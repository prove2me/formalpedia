-- Prove2me | solution 1 for DiazModulus.finite_setOf_hankel_ker_finrank_lt_along_line
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:21.311229+00:00
-- url     : https://prove2.me/submissions/98e27d4d-3cfc-48fe-90b5-84429da2576c

import Mathlib

open Polynomial

namespace DiazModulus

/-- Abstract lower semicontinuity of the rank along a line of linear maps. -/
theorem finite_setOf_hankel_ker_finrank_lt_along_line_aux_abstract {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] (L₀ L₁ : V →ₗ[k] W) :
    Set.Finite {t : k | Module.finrank k ↥(LinearMap.ker L₀) <
      Module.finrank k ↥(LinearMap.ker (L₀ + t • L₁))} := by
  classical
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.ker L₀)
  obtain ⟨R', hR⟩ := Submodule.exists_isCompl (LinearMap.range L₀)
  let π : W →ₗ[k] LinearMap.range L₀ := Submodule.projectionOnto _ _ hR
  let L₀' : U →ₗ[k] LinearMap.range L₀ :=
    (L₀.domRestrict U).codRestrict _ (fun u => LinearMap.mem_range_self L₀ u)
  have hL₀' : ∀ u : U, (L₀' u : W) = L₀ u := fun _ => rfl
  have hinj : Function.Injective L₀' := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have h0 : L₀ (u : V) = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.1 hu)
      simpa [hL₀'] using this
    have hmem : (u : V) ∈ LinearMap.ker L₀ ⊓ U := ⟨h0, u.2⟩
    rw [hU.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hsurj : Function.Surjective L₀' := by
    rintro ⟨y, v, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hU.sup_eq_top ▸ Submodule.mem_top : v ∈ _)
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    rw [hL₀']
    simp only
    rw [← hab, map_add, LinearMap.mem_ker.1 ha, zero_add]
  let e := LinearEquiv.ofBijective L₀' ⟨hinj, hsurj⟩
  let N : Module.End k U := e.symm.toLinearMap ∘ₗ π ∘ₗ L₁ ∘ₗ U.subtype
  have hfin := Module.End.finite_hasEigenvalue N
  refine (hfin.image (fun μ => -μ⁻¹)).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  -- a nonzero vector of `U` in the kernel of `L₀ + t • L₁`
  have hcompl := Submodule.finrank_add_eq_of_isCompl hU
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (L₀ + t • L₁)) U
  have hsup : Module.finrank k ↥(LinearMap.ker (L₀ + t • L₁) ⊔ U) ≤ Module.finrank k V :=
    Submodule.finrank_le _
  have hpos : Module.finrank k ↥(LinearMap.ker (L₀ + t • L₁) ⊓ U) ≠ 0 := by omega
  rw [Ne, Submodule.finrank_eq_zero, ← Ne, Submodule.ne_bot_iff] at hpos
  obtain ⟨x, ⟨hxk, hxU⟩, hx0⟩ := hpos
  set u : U := ⟨x, hxU⟩
  have hk : L₀ x + t • L₁ x = 0 := by simpa using LinearMap.mem_ker.1 hxk
  have hπ0 : π (L₀ x) = L₀' u := by
    have : L₀ x = ((L₀' u : LinearMap.range L₀) : W) := rfl
    rw [this]
    exact Submodule.projectionOnto_apply_left hR _
  have h1 : L₀' u + t • π (L₁ x) = 0 := by
    rw [← hπ0, ← map_smul, ← map_add, hk, map_zero]
  have h2 : u + t • N u = 0 := by
    have := congrArg e.symm h1
    rw [map_add, map_smul, map_zero] at this
    have he : e.symm (L₀' u) = u := e.symm_apply_apply u
    rw [he] at this
    exact this
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at h2
    exact hx0 (congrArg Subtype.val h2)
  refine ⟨-t⁻¹, ?_, by simp⟩
  show N.HasEigenvalue (-t⁻¹)
  have hNu : N u = (-t⁻¹) • u := by
    have h3 : t • N u = -u := eq_neg_of_add_eq_zero_right h2
    calc N u = t⁻¹ • (t • N u) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
      _ = (-t⁻¹) • u := by rw [h3, smul_neg, neg_smul]
  have hu0 : u ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hNu, hu0⟩

instance finite_setOf_hankel_ker_finrank_lt_along_line_aux_fd {k : Type*} [Field k] (n : ℕ) :
    FiniteDimensional k ↥(degreeLT k n) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv k n).symm

/-- Lower semicontinuity of the Hankel rank along a line: `rank B_{ψ₀ + tψ} < rank B_{ψ₀}` for
only finitely many `t`. -/
theorem finite_setOf_hankel_ker_finrank_lt_along_line {k : Type*} [Field k] (m : ℕ) (ψ₀ ψ : k[X] →ₗ[k] k) :
    Set.Finite {t : k | Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) <
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀ + t • ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1)))))} := by
  have key : ∀ t : k,
      (((LinearMap.mul k k[X]).compr₂ (ψ₀ + t • ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))) =
      (((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))) +
        t • (((LinearMap.mul k k[X]).compr₂ (ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))) := by
    intro t; ext f g
    simp only [LinearMap.domRestrict₁₂_apply, LinearMap.compr₂_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
  have := finite_setOf_hankel_ker_finrank_lt_along_line_aux_abstract
    (((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1)))
    (((LinearMap.mul k k[X]).compr₂ (ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1)))
  refine this.subset ?_
  intro t ht
  rw [Set.mem_ofPred_eq, key t] at ht
  exact ht

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m : ℕ) (ψ₀ ψ : k[X] →ₗ[k] k) :
    Set.Finite {t : k | Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) <
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀ + t • ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1)))))} :=
  DiazModulus.finite_setOf_hankel_ker_finrank_lt_along_line m ψ₀ ψ
