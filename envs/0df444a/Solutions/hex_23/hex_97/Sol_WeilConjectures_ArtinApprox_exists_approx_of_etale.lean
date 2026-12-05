-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.exists_approx_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:39.546509+00:00
-- url     : https://prove2.me/submissions/61bd3d9d-0651-46de-a447-f881132059a2

import Mathlib
import Definitions.hex_9d.hex_8d.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.exists_approx_of_etale`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u v w

section Morphisms

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [IsLocalRing R] [Algebra A R]

local notation "R̂" => AdicCompletion (maximalIdeal R) R

end Morphisms

section Main

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [HenselianLocalRing R] [Algebra A R]

local notation "R̂" => AdicCompletion (maximalIdeal R) R

variable {ι : Type w} {B : ι → Type u} [∀ j, CommRing (B j)] [∀ j, Algebra A (B j)]
  [∀ j, Algebra.Etale A (B j)] (φ : ∀ j, B j →ₐ[A] R)

variable {φ}

/-- Approximation for systems with coefficients in an étale algebra -/
theorem _root_.solution (hA : APIdealBaseCoeffs A R) {B' : Type u} [CommRing B']
    [Algebra A B'] [Algebra.Etale A B'] (φ' : B' →ₐ[A] R) {N r : ℕ}
    (g : Fin r → MvPolynomial (Fin N) B') (ŷ : Fin N → R̂)
    (hg : ∀ i, aeval ŷ ((g i).map (φ' : B' →+* R)) = 0) (c : ℕ) :
    ∃ y : Fin N → R, (∀ i, aeval y ((g i).map (φ' : B' →+* R)) = 0) ∧
      ∀ j, algebraMap R R̂ (y j) - ŷ j ∈ (maximalIdeal R ^ c).map (algebraMap R R̂) := by
  classical

  let P := MvPolynomial (Fin N) B'
  let J : Ideal P := Ideal.span (Set.range g)
  have hJ : J.FG := Submodule.fg_span (Set.finite_range g)
  have : Algebra.FinitePresentation A (P ⧸ J) := Algebra.FinitePresentation.quotient hJ

  let θ : B' →+* R̂ := (algebraMap R R̂).comp (φ' : B' →+* R)
  let τ₀ : P →ₐ[A] R̂ :=
    { eval₂Hom θ ŷ with
      commutes' := fun a ↦ by
        change eval₂ θ ŷ (algebraMap A P a) = _
        rw [MvPolynomial.algebraMap_apply, eval₂_C]
        simp only [θ, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgHom.commutes]
        exact (IsScalarTower.algebraMap_apply A R R̂ a).symm }
  have hτ₀ : ∀ p, τ₀ p = eval₂ θ ŷ p := fun _ ↦ rfl
  have hτ₀g : ∀ i, τ₀ (g i) = 0 := fun i ↦ by
    rw [hτ₀, ← hg i, aeval_def, eval₂_map]
  have hJτ : ∀ p ∈ J, τ₀ p = 0 := by
    intro p hp
    have : J ≤ RingHom.ker τ₀.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hτ₀g i
    exact this hp
  let τ : P ⧸ J →ₐ[A] R̂ := Ideal.Quotient.liftₐ J τ₀ hJτ
  have hτ : ∀ p, τ (Ideal.Quotient.mk J p) = τ₀ p := fun _ ↦ rfl

  obtain ⟨σ, hσ⟩ := hA.exists_algHom τ (max c 1)

  let ψ : B' →ₐ[A] R :=
    σ.comp ((Ideal.Quotient.mkₐ A J).comp (IsScalarTower.toAlgHom A B' P))
  have hψ : ∀ b, ψ b = σ (Ideal.Quotient.mk J (C b)) := fun _ ↦ rfl

  have hres : (Ideal.Quotient.mkₐ A (maximalIdeal R)).comp ψ =
      (Ideal.Quotient.mkₐ A (maximalIdeal R)).comp φ' := by
    refine AlgHom.ext fun b ↦ ?_
    have h1 := mk_eq_evalOneₐ_of_sub_mem (le_max_right c 1) (hσ (Ideal.Quotient.mk J (C b)))
    rw [hτ, hτ₀, eval₂_C] at h1
    have h2 : AdicCompletion.evalOneₐ (maximalIdeal R) (θ b) =
        Ideal.Quotient.mk (maximalIdeal R) (φ' b) := by
      change ((AdicCompletion.evalOneₐ (maximalIdeal R)).toRingHom.comp
        (algebraMap R R̂)) (φ' b) = _
      rw [AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk]
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hψ]
    rw [h1, h2]
  have hψφ : ψ = φ' :=
    (existsUnique_algHom_lift_of_etale ((Ideal.Quotient.mkₐ A (maximalIdeal R)).comp φ')).unique
      hres rfl

  let y : Fin N → R := fun k ↦ σ (Ideal.Quotient.mk J (X k))
  have hσmk : (σ : P ⧸ J →+* R).comp (Ideal.Quotient.mk J) = eval₂Hom (φ' : B' →+* R) y := by
    refine MvPolynomial.ringHom_ext (fun b ↦ ?_) (fun k ↦ ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, eval₂Hom_C]
      rw [← hψ, hψφ]
    · change σ _ = eval₂ _ y (X k)
      rw [eval₂_X]
  refine ⟨y, fun i ↦ ?_, fun k ↦ ?_⟩
  · rw [aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp, ← coe_eval₂Hom,
      ← hσmk, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self i)), map_zero]
  · have h := hσ (Ideal.Quotient.mk J (X k))
    rw [hτ, hτ₀, eval₂_X] at h
    exact Ideal.map_mono (Ideal.pow_le_pow_right (le_max_left c 1)) h

end Main

end WeilConjectures.ArtinApprox
end

end
