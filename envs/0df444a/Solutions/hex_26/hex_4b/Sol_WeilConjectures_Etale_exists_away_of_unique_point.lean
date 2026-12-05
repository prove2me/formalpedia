-- Prove2me | solution 1 for WeilConjectures.Etale.exists_away_of_unique_point
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:07.144338+00:00
-- url     : https://prove2.me/submissions/e61258b4-7b7f-41e1-be2e-1f4fcb5b9130

import Mathlib
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Theorems.hex_30.hex_ae.Thm_WeilConjectures_Etale_exists_smul_mem_range_of_unique

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_away_of_unique_point`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open TensorProduct

namespace WeilConjectures.Etale

universe u

section UniquePoint

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] [Module.Finite R T]
  [Algebra.Etale R T] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in

/-- A finite étale algebra with a unique geometric point is trivial after inverting an element -/
theorem _root_.solution (μ₀ : T →ₐ[R] Ω) (huniq : ∀ μ : T →ₐ[R] Ω, μ = μ₀) :
    ∃ a : R, algebraMap R Ω a ≠ 0 ∧ (∀ t : T, ∃ c : R, a • t = algebraMap R T c) ∧
      (∀ c : R, algebraMap R T c = 0 → ∃ n : ℕ, a ^ n * c = 0) := by

  set r := RingHom.ker (algebraMap R Ω) with hr
  have : r.IsPrime := RingHom.ker_isPrime _
  set R' := RingHom.ker μ₀.toRingHom with hR'
  have : R'.IsPrime := RingHom.ker_isPrime _
  have hcomap : ∀ μ : T →ₐ[R] Ω, (RingHom.ker μ.toRingHom).comap (algebraMap R T) = r := by
    intro μ
    ext x
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, hr]
  have : R'.LiesOver r := ⟨(hcomap μ₀).symm⟩

  have hR : ∀ Q : Ideal T, Q.IsPrime → Q.LiesOver r → Q = R' := by
    intro Q hQ hQr
    have hQc : Q.comap (algebraMap R T) = RingHom.ker (algebraMap R Ω) :=
      (Ideal.over_def Q r).symm
    obtain ⟨μ, hμ⟩ := exists_algHom_ker_eq (Ω := Ω) Q hQc
    rw [← hμ, huniq μ]

  have hκ : Function.Bijective
      (Ideal.ResidueField.mapₐ r R' (Algebra.ofId R T) (R'.over_def r)) := by
    let _ := Localization.AtPrime.algebraOfLiesOver r R'
    have : Algebra.IsSeparable r.ResidueField R'.ResidueField := inferInstance
    have : Module.Finite r.ResidueField R'.ResidueField := inferInstance
    let ι : r.ResidueField →+* Ω := Ideal.ResidueField.lift r (algebraMap R Ω) le_rfl
      (fun x hx ↦ by
        simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
        exact Ne.isUnit hx)
    let _ : Algebra r.ResidueField Ω := ι.toAlgebra
    have hι : ∀ x : R, ι (algebraMap R _ x) = algebraMap R Ω x := fun x ↦
      Ideal.ResidueField.lift_algebraMap _ _ _ _ x
    have hsub : Subsingleton (R'.ResidueField →ₐ[r.ResidueField] Ω) := by
      refine ⟨fun σ₁ σ₂ ↦ ?_⟩
      let lift : (R'.ResidueField →ₐ[r.ResidueField] Ω) → (T →ₐ[R] Ω) := fun σ ↦
        { (σ.toRingHom.comp (algebraMap T R'.ResidueField)) with
          commutes' := fun x ↦ by
            change σ (algebraMap T _ (algebraMap R T x)) = algebraMap R Ω x
            rw [← IsScalarTower.algebraMap_apply R T R'.ResidueField,
              IsScalarTower.algebraMap_apply R r.ResidueField R'.ResidueField, σ.commutes]
            exact hι x }
      have h12 : lift σ₁ = lift σ₂ := (huniq _).trans (huniq _).symm
      apply AlgHom.coe_ringHom_injective
      apply Ideal.ResidueField.ringHom_ext
      ext t
      exact congrArg (fun μ : T →ₐ[R] Ω ↦ μ t) h12
    exact bijective_algebraMap_of_subsingleton hsub

  obtain ⟨b, hbr, hb⟩ := exists_smul_mem_range_of_unique r R' hR hκ
  have hbΩ : algebraMap R Ω b ≠ 0 := hbr

  let Rb := Localization.Away b
  let Tb := Localization.Away (algebraMap R T b)
  let φb : Rb →+* Tb := Localization.awayMap (algebraMap R T) b
  have hsurj : Function.Surjective φb := by
    refine Localization.awayMap_surjective_iff.2 (fun t ↦ ?_)
    obtain ⟨β, hβ⟩ := hb t
    refine ⟨β, 1, ?_⟩
    rw [pow_one, ← hβ, Algebra.smul_def]
  let _ : Algebra Rb Tb := φb.toAlgebra
  have htow : IsScalarTower R Rb Tb := IsScalarTower.of_algebraMap_eq (fun z ↦ by
    change algebraMap R Tb z = φb (algebraMap R Rb z)
    rw [IsScalarTower.algebraMap_apply R T Tb]
    exact (IsLocalization.map_eq _ _).symm)
  have : Algebra.Etale R Tb := Algebra.Etale.comp R T Tb
  have : Algebra.Etale Rb Tb := Algebra.Etale.of_restrictScalars R Rb Tb
  have hidem : IsIdempotentElem (RingHom.ker (algebraMap Rb Tb)) :=
    (Algebra.FormallyEtale.iff_of_surjective hsurj).1 inferInstance
  have hfg : (RingHom.ker (Algebra.ofId Rb Tb).toRingHom).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId Rb Tb) hsurj
  obtain ⟨j, hj, hJ⟩ := (Ideal.isIdempotentElem_iff_of_fg _ hfg).1 hidem
  have hjker : φb j = 0 := by
    have : j ∈ RingHom.ker (Algebra.ofId Rb Tb).toRingHom := by
      rw [hJ]; exact Ideal.mem_span_singleton_self j
    exact this

  have hbu : IsUnit (algebraMap R Ω b) := Ne.isUnit hbΩ
  let χb : Rb →+* Ω := IsLocalization.Away.lift b hbu
  have hμb : IsUnit (μ₀.toRingHom (algebraMap R T b)) := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, μ₀.commutes]; exact hbu
  let μb : Tb →+* Ω := IsLocalization.Away.lift (algebraMap R T b) hμb
  have hcomp : μb.comp φb = χb := by
    refine IsLocalization.ringHom_ext (Submonoid.powers b) (RingHom.ext fun z ↦ ?_)
    simp only [RingHom.comp_apply, φb, IsLocalization.Away.lift_eq, χb, μb]
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
      IsLocalization.Away.lift_eq]
    exact μ₀.commutes z
  have hχj : χb j = 0 := by rw [← hcomp, RingHom.comp_apply, hjker, map_zero]

  obtain ⟨⟨g, s⟩, hg⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) (1 - j)
  have hgs : (1 - j) * algebraMap R Rb s = algebraMap R Rb g := by
    rw [← hg, IsLocalization.mk'_spec]
  have hgΩ : algebraMap R Ω g ≠ 0 := by
    have := congrArg χb hgs
    rw [map_mul, map_sub, map_one, hχj, sub_zero, one_mul] at this
    simp only [χb, IsLocalization.Away.lift_eq] at this
    obtain ⟨n, hn⟩ := s.2
    rw [← this, ← hn, map_pow]
    exact pow_ne_zero _ hbΩ
  refine ⟨b * g, by rw [map_mul]; exact mul_ne_zero hbΩ hgΩ, fun t ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := hb t
    refine ⟨g * β, ?_⟩
    rw [mul_comm b g, mul_smul, hβ, Algebra.smul_def, map_mul]
  ·
    have hcφ : φb (algebraMap R Rb c) = 0 := by
      change Localization.awayMap (algebraMap R T) b (algebraMap R Rb c) = 0
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq, hc, map_zero]
    have hcJ : algebraMap R Rb c ∈ RingHom.ker (Algebra.ofId Rb Tb).toRingHom := hcφ
    rw [hJ, Ideal.mem_span_singleton'] at hcJ
    obtain ⟨w, hw⟩ := hcJ
    have h1 : algebraMap R Rb (g * c) = 0 := by
      have hj0 : j * (1 - j) = 0 := by rw [mul_sub, mul_one, hj.eq, sub_self]
      rw [map_mul, ← hgs, ← hw]
      linear_combination (algebraMap R Rb s * w) * hj0
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers b) Rb _).1 h1
    refine ⟨m + 1, ?_⟩
    change b ^ m * (g * c) = 0 at hm
    calc (b * g) ^ (m + 1) * c = (b * g ^ m) * (b ^ m * (g * c)) := by ring
      _ = 0 := by rw [hm, mul_zero]

end UniquePoint

section Split

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  [Algebra.Etale A B] {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]

end Split

end WeilConjectures.Etale
end

end
