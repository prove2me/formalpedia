-- Prove2me | Definitions.hex_a0.hex_19.Def_WeilConjectures_Etale_FiniteGeometricPoints
-- name    : WeilConjectures_Etale_FiniteGeometricPoints
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:24.743173+00:00
-- url     : https://prove2.me/theorems/a019a0b9-0d62-55d5-bbc4-6a9ae9220736
-- title:
--   Geometric points of finite algebras
-- statement:
--   For a finite ring map $R\to S$, an algebraically closed field $\Omega$ and a prime $\mathfrak q$ of $S$, every map $R\to\Omega$ with kernel under $\mathfrak q$ extends to $S$ with kernel $\mathfrak q$ (`exists_algHom_ker_eq`). Maps from a finite product of rings to a field factor through one factor (`exists_factor_pi`). `evPt` evaluates a tensor product at a pair of points.
-- source:
--   Standard (lying over and going up; e.g. Atiyah–Macdonald, Ch. 5). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_aa.hex_10.Def_WeilConjectures_Etale_FiniteSplitResidueFields
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points of finite algebras -/

open TensorProduct

namespace WeilConjectures.Etale

universe u v

section Lemmas

set_option backward.isDefEq.respectTransparency false in

theorem exists_algHom_ker_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] (𝔮 : Ideal S)
    [𝔮.IsPrime] (h𝔮 : 𝔮.comap (algebraMap R S) = RingHom.ker (algebraMap R Ω)) :
    ∃ μ : S →ₐ[R] Ω, RingHom.ker μ.toRingHom = 𝔮 := by
  set P := RingHom.ker (algebraMap R Ω)
  have : P.IsPrime := RingHom.ker_isPrime _
  have : 𝔮.LiesOver P := ⟨h𝔮.symm⟩
  let _ := Localization.AtPrime.algebraOfLiesOver P 𝔮
  have : Algebra.QuasiFiniteAt R 𝔮 := inferInstance
  have : Module.Finite P.ResidueField 𝔮.ResidueField := inferInstance
  have : Algebra.IsAlgebraic P.ResidueField 𝔮.ResidueField := inferInstance
  let ι : P.ResidueField →+* Ω := Ideal.ResidueField.lift P (algebraMap R Ω) le_rfl
    (fun x hx ↦ by
      simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      exact Ne.isUnit hx)
  let _ : Algebra P.ResidueField Ω := ι.toAlgebra
  let L : 𝔮.ResidueField →ₐ[P.ResidueField] Ω := IsAlgClosed.lift
  refine ⟨{ (L.toRingHom.comp (algebraMap S 𝔮.ResidueField)) with
    commutes' := fun r ↦ ?_ }, ?_⟩
  · change L (algebraMap S _ (algebraMap R S r)) = algebraMap R Ω r
    rw [← IsScalarTower.algebraMap_apply R S 𝔮.ResidueField,
      IsScalarTower.algebraMap_apply R P.ResidueField 𝔮.ResidueField, L.commutes]
    exact Ideal.ResidueField.lift_algebraMap _ _ _ _ r
  · ext x
    change L (algebraMap S _ x) = 0 ↔ x ∈ 𝔮
    rw [map_eq_zero_iff L (L : 𝔮.ResidueField →+* Ω).injective,
      Ideal.algebraMap_residueField_eq_zero]

theorem exists_factor_pi {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, CommRing (M i)]
    {Ω : Type*} [Field Ω] (ν : (∀ i, M i) →+* Ω) (i₀ : ι) (x : M i₀)
    (hx : ν (Pi.single i₀ x) ≠ 0) :
    ∃ ν' : M i₀ →+* Ω, ∀ z, ν z = ν' (z i₀) := by
  set ε : ∀ i, M i := Pi.single i₀ 1
  have hz : ∀ z : ∀ i, M i, ε * z = Pi.single i₀ (z i₀) := by
    intro z
    ext i
    by_cases h : i = i₀
    · subst h
      simp [ε]
    · simp [ε, h]
  have hε0 : ν ε ≠ 0 := fun h ↦ hx (by
    rw [show (Pi.single i₀ x : ∀ i, M i) = ε * Pi.single i₀ x by rw [hz]; simp, map_mul, h,
      zero_mul])
  have hε1 : ν ε = 1 := by
    have h1 : ν ε * ν ε = ν ε := by
      rw [← map_mul, hz]
      simp [ε]
    exact mul_left_cancel₀ hε0 (h1.trans (mul_one _).symm)
  let ν' : M i₀ →+* Ω :=
    { toFun := fun c ↦ ν (Pi.single i₀ c)
      map_one' := hε1
      map_mul' := fun c d ↦ by rw [Pi.single_mul, map_mul]
      map_zero' := by simp
      map_add' := fun c d ↦ by rw [Pi.single_add, map_add] }
  refine ⟨ν', fun z ↦ ?_⟩
  change ν z = ν (Pi.single i₀ (z i₀))
  rw [← hz, map_mul, hε1, one_mul]

end Lemmas

section Split

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  {Ω : Type v} [Field Ω] [Algebra A Ω]

noncomputable def evPt {A' : Type*} [CommRing A'] [Algebra A A'] (φ : A' →ₐ[A] Ω)
    (β : B →ₐ[A] Ω) : A' ⊗[A] B →ₐ[A] Ω :=
  Algebra.TensorProduct.lift φ β (fun _ _ ↦ .all _ _)

omit [Module.Finite A B] in
@[simp] lemma evPt_tmul {A' : Type*} [CommRing A'] [Algebra A A'] (φ : A' →ₐ[A] Ω)
    (β : B →ₐ[A] Ω) (a : A') (b : B) : evPt φ β (a ⊗ₜ b) = φ a * β b := by
  simp [evPt]

end Split

end WeilConjectures.Etale


