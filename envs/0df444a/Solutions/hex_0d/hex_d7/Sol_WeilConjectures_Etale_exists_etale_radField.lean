-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_radField
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:26.36857+00:00
-- url     : https://prove2.me/submissions/ff83973f-aad9-436c-895e-b77862de1560

import Mathlib
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad
import Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions
import Theorems.hex_c7.hex_83.Thm_WeilConjectures_Etale_exists_etale_algHom_mem_range
import Theorems.hex_e2.hex_06.Thm_WeilConjectures_Etale_exists_lift_polynomial
import Theorems.hex_0b.hex_5f.Thm_WeilConjectures_Etale_mem_radField_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_radField`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section Step

variable {A : Type u} [CommRing A] {Ω : Type v} [Field Ω] [Algebra A Ω]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in

/-- Quasi-finite points become radicial after an étale extension -/
theorem _root_.solution {C : Type u} [CommRing C] [Algebra A C] [Algebra.FiniteType A C]
    [Algebra.QuasiFinite A C] (γ : C →ₐ[A] Ω) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (φ₁ : A₁ →ₐ[A] Ω), ∀ c, γ c ∈ radField φ₁.toRingHom := by
  set P := RingHom.ker (algebraMap A Ω)
  have : P.IsPrime := RingHom.ker_isPrime _
  set Q := RingHom.ker γ.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : Q.LiesOver P := ⟨by
    ext a
    simp [Ideal.under, Q, P]⟩
  have : Algebra.QuasiFiniteAt A Q := inferInstance
  let _ := Localization.AtPrime.algebraOfLiesOver P Q
  have : Module.Finite P.ResidueField Q.ResidueField := inferInstance
  have : Algebra.IsAlgebraic P.ResidueField Q.ResidueField := inferInstance
  let ι₀ : P.ResidueField →+* Ω := Ideal.ResidueField.lift P (algebraMap A Ω) le_rfl
    (fun x hx ↦ by
      simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      exact Ne.isUnit hx)
  have hι₀ : ∀ a, ι₀ (algebraMap A _ a) = algebraMap A Ω a := fun a ↦
    Ideal.ResidueField.lift_algebraMap _ _ _ _ a
  let ιQ : Q.ResidueField →+* Ω := Ideal.ResidueField.lift Q γ.toRingHom le_rfl
    (fun x hx ↦ by
      simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      exact Ne.isUnit hx)
  have hιQ : ∀ c, ιQ (algebraMap C _ c) = γ c := fun c ↦
    Ideal.ResidueField.lift_algebraMap _ _ _ _ c
  have hcomp : ∀ z : P.ResidueField, ιQ (algebraMap P.ResidueField Q.ResidueField z) = ι₀ z := by
    intro z
    obtain ⟨a, b, hb, hab⟩ := exists_mul_algebraMap_eq P z
    have hb' : ι₀ (algebraMap A _ b) ≠ 0 := (map_ne_zero ι₀).2 hb
    have key : ∀ a₀ : A, ιQ (algebraMap P.ResidueField Q.ResidueField (algebraMap A _ a₀)) =
        ι₀ (algebraMap A _ a₀) := fun a₀ ↦ by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A C Q.ResidueField,
        hιQ, hι₀, AlgHom.commutes]
    have h1 := congrArg (fun w ↦ ιQ (algebraMap P.ResidueField Q.ResidueField w)) hab
    simp only [map_mul, key] at h1
    have h2 := congrArg ι₀ hab
    simp only [map_mul] at h2
    exact (mul_left_inj' hb').1 (h1.trans h2.symm)

  set S := separableClosure P.ResidueField Q.ResidueField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element P.ResidueField S
  have hαsep : IsSeparable P.ResidueField α := Algebra.IsSeparable.isSeparable _ α
  set h := minpoly P.ResidueField α
  have hs : h.Separable := hαsep
  set θ := ιQ (α : Q.ResidueField)
  have hval : ∀ g : P.ResidueField[X], ιQ ((aeval α g : S) : Q.ResidueField) = eval₂ ι₀ θ g := by
    intro g
    induction g using Polynomial.induction_on with
    | C a =>
      simp only [aeval_C, eval₂_C]
      exact hcomp a
    | add p r hp hr =>
      simp only [map_add, IntermediateField.coe_add, eval₂_add, hp, hr]
    | monomial n a _ =>
      simp only [map_mul, aeval_C, map_pow, aeval_X, IntermediateField.coe_mul,
        IntermediateField.coe_pow, eval₂_mul, eval₂_C, eval₂_X_pow, map_pow]
      exact congrArg (· * θ ^ (n + 1)) (hcomp a)
  have hθ : eval θ (h.map ι₀) = 0 := by
    rw [eval_map, ← hval, minpoly.aeval]
    simp
  obtain ⟨F, hlc, hroots⟩ := exists_lift_polynomial P ι₀ hι₀ h hs
  obtain ⟨hF, hF'⟩ := hroots θ hθ
  obtain ⟨A₁, _, _, _, φ₁, ⟨y, hy⟩⟩ := exists_etale_algHom_mem_range F θ hF hF' hlc
  set K := Subfield.closure (Set.range φ₁.toRingHom)
  have hθK : θ ∈ K := Subfield.subset_closure ⟨y, hy⟩
  have hι₀K : ∀ z, ι₀ z ∈ K := by
    intro z
    obtain ⟨a, b, hb, hab⟩ := exists_mul_algebraMap_eq P z
    have hb' : ι₀ (algebraMap A _ b) ≠ 0 := (map_ne_zero ι₀).2 hb
    have h1 := congrArg ι₀ hab
    rw [map_mul] at h1
    rw [eq_div_of_mul_eq hb' h1, hι₀, hι₀]
    refine div_mem (Subfield.subset_closure ⟨algebraMap A A₁ a, ?_⟩)
      (Subfield.subset_closure ⟨algebraMap A A₁ b, ?_⟩)
    · exact φ₁.commutes a
    · exact φ₁.commutes b
  have hevalK : ∀ g : P.ResidueField[X], eval₂ ι₀ θ g ∈ K := by
    intro g
    induction g using Polynomial.induction_on with
    | C a => simpa using hι₀K a
    | add p r hp hr => rw [eval₂_add]; exact add_mem hp hr
    | monomial n a _ =>
      rw [eval₂_mul, eval₂_C, eval₂_X_pow]
      exact mul_mem (hι₀K a) (pow_mem hθK _)
  have hSK : ∀ s : S, ιQ (s : Q.ResidueField) ∈ K := by
    intro s
    have hsmem : s ∈ IntermediateField.adjoin P.ResidueField {α} := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α),
      Algebra.adjoin_singleton_eq_range_aeval] at hsmem
    obtain ⟨g, rfl⟩ := hsmem
    exact (hval g).symm ▸ hevalK g
  refine ⟨A₁, inferInstance, inferInstance, inferInstance, φ₁, fun c ↦ ?_⟩

  have : IsPurelyInseparable S Q.ResidueField :=
    separableClosure.isPurelyInseparable P.ResidueField Q.ResidueField
  have : ExpChar Q.ResidueField (ringExpChar S) :=
    expChar_of_injective_algebraMap (algebraMap S Q.ResidueField).injective _
  have : ExpChar Ω (ringExpChar S) := expChar_of_injective_ringHom ιQ.injective _
  have hq : ringExpChar Ω = ringExpChar S := ringExpChar.eq Ω _
  obtain ⟨n, s, hsn⟩ := IsPurelyInseparable.pow_mem S (ringExpChar S) (algebraMap C Q.ResidueField c)
  rw [mem_radField_iff, hq]
  refine ⟨n, ?_⟩
  rw [← hιQ, ← map_pow, ← hsn]
  exact hSK s

end Step

end WeilConjectures.Etale

end
