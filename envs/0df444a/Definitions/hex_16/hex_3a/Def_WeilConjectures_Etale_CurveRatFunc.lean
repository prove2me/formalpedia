-- Prove2me | Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
-- name    : WeilConjectures_Etale_CurveRatFunc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:41.262178+00:00
-- url     : https://prove2.me/theorems/163a22b8-12ec-5f13-8afe-427f414ef4ff
-- title:
--   The function field of a smooth curve is finite over a rational function field
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$.
--   - A proper $c$ has quasi-compact source (`compactSpace_of_isProper`).
--   - On a nonempty affine open $U$, there is an injective finite ring map $k[T]\to\Gamma(X,U)$ extending the structure map $k\to\Gamma(X,U)$ (`exists_polynomial_finite`); $\Gamma(X,U)$ has a nonzero maximal ideal.
--   - Consequently $K(X)$ admits a $k(T)$-algebra structure making it finite-dimensional (`exists_finiteDimensional_ratFunc`), and contains an element $t$ transcendental over $k$ with $K(X)$ finite over $k(t)$ (`exists_transcendental_finiteDimensional`).
-- source:
--   Noether normalisation in dimension one; auxiliary lemmas of this formalization, no specific source checked. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_34.hex_01.Def_WeilConjectures_Curve_NoetherCurve
import Definitions.hex_de.hex_e1.Def_WeilConjectures_Etale_DivisorExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The function field of a smooth curve is finite over a rational function field -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped nonZeroDivisors

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

omit [IsIntegral X] [SmoothOfRelativeDimension 1 c] in
include c in

theorem compactSpace_of_isProper [IsProper c] : CompactSpace X :=
  QuasiCompact.compactSpace_of_compactSpace c

omit [SmoothOfRelativeDimension 1 c] in
lemma kappa_eq {U : X.Opens} (hU : IsAffineOpen U) :
    kappa c hU = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appLE ⊤ U le_top := by
  apply Spec.map_injective
  rw [specMap_kappa, Spec.map_comp, ← IsAffineOpen.SpecMap_appLE_fromSpec c (isAffineOpen_top _) hU,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]

omit [SmoothOfRelativeDimension 1 c] in

lemma algebraMap_kappa {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (a : k) :
    algebraMap Γ(X, U) X.functionField (kappa c hU a) = AlgebraicCurve.baseToFunctionField c a := by
  rw [kappa_eq]
  simp only [AlgebraicCurve.baseToFunctionField, Scheme.Hom.appLE, RingHom.comp_apply]
  change X.presheaf.germ U (genericPoint X) _ (X.presheaf.map (homOfLE le_top).op
    (c.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a))) = _
  rw [TopCat.Presheaf.germ_res_apply]

include c in

lemma exists_maximal_ne_bot {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    ∃ m : Ideal Γ(X, U), m.IsMaximal ∧ m ≠ ⊥ := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X, U)
  refine ⟨m, hm, fun h ↦ ?_⟩
  have : SmoothOfRelativeDimension 1 (hU.fromSpec ≫ c) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (hU.fromSpec ≫ c))
  subst h
  have hdvr := Curve.isDVR_localization_of_smooth (hU.fromSpec ≫ c) ⊥
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (⊥ : Ideal Γ(X, U))) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
  exact IsDiscreteValuationRing.not_isField _
    ((IsLocalRing.isField_iff_maximalIdeal_eq).2 hmax)

include c in

theorem exists_polynomial_finite {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    ∃ φ : k[X] →+* Γ(X, U), Function.Injective φ ∧ φ.Finite ∧ ∀ a, φ (C a) = kappa c hU a := by
  let := (kappa c hU).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := RingHom.finiteType_algebraMap.mp (kappa_finiteType c hU)
  have := isDedekindDomain_affine c hU
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k Γ(X, U)
  obtain ⟨m, hm, hm0⟩ := exists_maximal_ne_bot c hU
  obtain rfl := Curve.eq_one_of_finite_inj g hg hfin m hm0
  let e : MvPolynomial (Fin 1) k ≃ₐ[k] k[X] := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  refine ⟨(g.comp e.symm.toAlgHom).toRingHom, hg.comp e.symm.injective,
    RingHom.Finite.comp hfin (RingHom.Finite.of_surjective _ e.symm.surjective), fun a ↦ ?_⟩
  change g (e.symm (algebraMap k k[X] a)) = _
  rw [AlgEquiv.commutes, AlgHom.commutes]
  rfl

include c in

theorem exists_finiteDimensional_ratFunc :
    ∃ _ : Algebra (RatFunc k) X.functionField, FiniteDimensional (RatFunc k) X.functionField := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (Nonempty.some (inferInstance : Nonempty X))) isOpen_univ
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  obtain ⟨φ, hφ, hfin, -⟩ := exists_polynomial_finite c hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  let := φ.toAlgebra
  let ψ : k[X] →+* X.functionField := (algebraMap Γ(X, U) X.functionField).comp φ
  let := ψ.toAlgebra
  have : IsScalarTower k[X] Γ(X, U) X.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hψ : Function.Injective ψ := (IsFractionRing.injective Γ(X, U) X.functionField).comp hφ
  let ρ : RatFunc k →+* X.functionField := IsFractionRing.lift hψ
  let := ρ.toAlgebra
  have : IsScalarTower k[X] (RatFunc k) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (IsFractionRing.lift_algebraMap hψ p).symm
  have : Module.Finite k[X] Γ(X, U) := hfin
  have : FaithfulSMul k[X] Γ(X, U) := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have : Algebra.IsIntegral k[X] Γ(X, U) := inferInstance
  have : Algebra.IsAlgebraic k[X] Γ(X, U) := inferInstance
  exact ⟨_, Module.Finite.of_isLocalization k[X] Γ(X, U) k[X]⁰⟩

include c in

theorem exists_transcendental_finiteDimensional :
    letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∃ t : X.functionField, Transcendental k t ∧
      FiniteDimensional (IntermediateField.adjoin k ({t} : Set X.functionField)) X.functionField := by
  letI := (AlgebraicCurve.baseToFunctionField c).toAlgebra
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (Nonempty.some (inferInstance : Nonempty X))) isOpen_univ
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  obtain ⟨φ, hφ, hfin, hC⟩ := exists_polynomial_finite c hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  let := φ.toAlgebra
  let ψ : k[X] →+* X.functionField := (algebraMap Γ(X, U) X.functionField).comp φ
  have hψ : Function.Injective ψ := (IsFractionRing.injective Γ(X, U) X.functionField).comp hφ
  have hψC : ∀ a, ψ (C a) = algebraMap k X.functionField a := fun a ↦ by
    change algebraMap Γ(X, U) X.functionField (φ (C a)) = _
    rw [hC, algebraMap_kappa]
    rfl
  set t := ψ Polynomial.X
  have haeval : ((aeval t : k[X] →ₐ[k] X.functionField) : k[X] →+* X.functionField) = ψ := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.coe_coe, aeval_C, hψC]
    · rw [RingHom.coe_coe, aeval_X]
  have ht : Transcendental k t := by
    rw [transcendental_iff_injective]
    intro p q h
    apply hψ
    rw [← haeval]
    exact h

  let := ψ.toAlgebra
  have : IsScalarTower k[X] Γ(X, U) X.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ρ : RatFunc k →+* X.functionField := IsFractionRing.lift hψ
  let := ρ.toAlgebra
  have : IsScalarTower k[X] (RatFunc k) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun p ↦ (IsFractionRing.lift_algebraMap hψ p).symm
  have : Module.Finite k[X] Γ(X, U) := hfin
  have : FaithfulSMul k[X] Γ(X, U) := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have : Algebra.IsIntegral k[X] Γ(X, U) := inferInstance
  have : Algebra.IsAlgebraic k[X] Γ(X, U) := inferInstance
  have hfd : Module.Finite (RatFunc k) X.functionField :=
    Module.Finite.of_isLocalization k[X] Γ(X, U) k[X]⁰
  refine ⟨t, ht, ?_⟩
  let e₁ := RatFunc.algEquivOfTranscendental t ht
  have he : (algebraMap (IntermediateField.adjoin k ({t} : Set X.functionField))
      X.functionField).comp e₁.toRingEquiv.toRingHom =
      (RingEquiv.refl X.functionField).toRingHom.comp (algebraMap (RatFunc k) X.functionField) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.refl_apply, RingHom.coe_coe]
      change ((e₁ (algebraMap k[X] (RatFunc k) (C a)) : _) : X.functionField) = ρ _
      rw [RatFunc.algEquivOfTranscendental_algebraMap, aeval_C, IsFractionRing.lift_algebraMap,
        hψC]
      rfl
    · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.refl_apply, RingHom.coe_coe]
      change ((e₁ (algebraMap k[X] (RatFunc k) Polynomial.X) : _) : X.functionField) = ρ _
      rw [RatFunc.algEquivOfTranscendental_algebraMap, aeval_X, IsFractionRing.lift_algebraMap]
      rfl
  exact Module.Finite.of_equiv_equiv e₁.toRingEquiv (RingEquiv.refl _) he

end WeilConjectures.Etale


