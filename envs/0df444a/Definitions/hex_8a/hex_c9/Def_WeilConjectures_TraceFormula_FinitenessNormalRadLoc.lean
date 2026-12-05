-- Prove2me | Definitions.hex_8a.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessNormalRadLoc
-- name    : WeilConjectures_TraceFormula_FinitenessNormalRadLoc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:43.774466+00:00
-- url     : https://prove2.me/theorems/8ac928ae-9623-5569-b587-618d5b23c6fb
-- title:
--   Localizing radicial data
-- statement:
--   For radicial data `R` over $A_a$ and $c\in A$: `A'c` $=R.A'_c$, `liftMap` $:A_{ac}\to$ `A'c`, `ψ` $:A_a\to A_{ac}$, a pullback square of spectra (`isPullback_away`), and `R.away` the radicial data over $A_{ac}$ (when $c\ne0$ in $A'$).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Localizing radicial data -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

namespace RadicialData

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {a : A}
  (R : RadicialData K A a)

set_option backward.isDefEq.respectTransparency.types false

theorem isUnit_algebraMap_a : IsUnit (algebraMap A R.A' a) := by
  rw [IsScalarTower.algebraMap_apply A (Localization.Away a) R.A']
  exact (IsLocalization.Away.algebraMap_isUnit a).map _

section Away

variable (c : A)

/-- The localization of `R.A'` at the image of `c`. -/
abbrev A'c : Type := Localization.Away (algebraMap A R.A' c)

theorem isUnit_ac : IsUnit (algebraMap A (R.A'c c) (a * c)) := by
  rw [map_mul, IsScalarTower.algebraMap_apply A R.A' (R.A'c c) a,
    IsScalarTower.algebraMap_apply A R.A' (R.A'c c) c]
  exact (R.isUnit_algebraMap_a.map _).mul (IsLocalization.Away.algebraMap_isUnit _)

/-- The ring map `A_{ac} → R.A'_c`. -/
def liftMap : Localization.Away (a * c) →+* R.A'c c :=
  IsLocalization.Away.lift (a * c) (R.isUnit_ac c)

theorem liftMap_comp : (R.liftMap c).comp (algebraMap A (Localization.Away (a * c))) =
    algebraMap A (R.A'c c) :=
  IsLocalization.Away.lift_comp _ _

/-- The localization map `A_a → A_{ac}`. -/
def ψ : Localization.Away a →+* Localization.Away (a * c) :=
  IsLocalization.Away.awayToAwayRight a c

theorem ψ_comp : (ψ (a := a) c).comp (algebraMap A (Localization.Away a)) =
    algebraMap A (Localization.Away (a * c)) := by
  ext x; exact IsLocalization.Away.awayToAwayRight_eq a c x

theorem ring_square : (algebraMap R.A' (R.A'c c)).comp (algebraMap (Localization.Away a) R.A') =
    (R.liftMap c).comp (ψ c) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  rw [RingHom.comp_assoc, RingHom.comp_assoc, ψ_comp, liftMap_comp, ← IsScalarTower.algebraMap_eq,
    ← IsScalarTower.algebraMap_eq]

theorem range_comap_ψ (y : PrimeSpectrum (Localization.Away a)) :
    y ∈ Set.range (PrimeSpectrum.comap (ψ (a := a) c)) ↔
      a * c ∉ (PrimeSpectrum.comap (algebraMap A (Localization.Away a)) y).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen, ← SetLike.mem_coe, ← PrimeSpectrum.localization_away_comap_range
    (Localization.Away (a * c)) (a * c)]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [← ψ_comp c, PrimeSpectrum.comap_comp_apply]
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hinj : Function.Injective (PrimeSpectrum.comap (algebraMap A (Localization.Away a))) :=
      PrimeSpectrum.localization_comap_injective _ (Submonoid.powers a)
    apply hinj
    rw [← hz, ← PrimeSpectrum.comap_comp_apply, ψ_comp]

theorem mem_range_iff (x : PrimeSpectrum R.A') :
    PrimeSpectrum.comap (algebraMap (Localization.Away a) R.A') x ∈
        Set.range (PrimeSpectrum.comap (ψ (a := a) c)) ↔
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R.A' (R.A'c c))) := by
  rw [range_comap_ψ, PrimeSpectrum.localization_away_comap_range (R.A'c c) (algebraMap A R.A' c),
    ← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq, SetLike.mem_coe,
    PrimeSpectrum.mem_basicOpen]
  change algebraMap A R.A' (a * c) ∉ x.asIdeal ↔ algebraMap A R.A' c ∉ x.asIdeal
  rw [map_mul]
  constructor
  · exact fun h hc ↦ h (Ideal.mul_mem_left _ _ hc)
  · intro h hm
    rcases x.2.mem_or_mem hm with h1 | h1
    · exact x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 R.isUnit_algebraMap_a)
    · exact h h1

theorem isPullback_away :
    IsPullback (Spec.map (CommRingCat.ofHom (R.liftMap c)))
      (Spec.map (CommRingCat.ofHom (algebraMap R.A' (R.A'c c))))
      (Spec.map (CommRingCat.ofHom (ψ (a := a) c)))
      (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) R.A'))) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (ψ (a := a) c))) := by
    have : Spec.map (CommRingCat.ofHom (ψ (a := a) c)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (a * c)))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ψ_comp]
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (ψ (a := a) c)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))) := by
      rw [this]; infer_instance
    exact IsOpenImmersion.of_comp _
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
  refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ring_square]
  · ext x
    exact R.mem_range_iff c x

theorem pow_mem_away (b : R.A'c c) : ∃ n : ℕ, b ^ ringExpChar A ^ n ∈ (R.liftMap c).range := by
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (algebraMap A R.A' c)) b
  obtain ⟨n, z, hz⟩ := R.pow_mem y
  obtain ⟨m, hm⟩ := s.2
  set N := ringExpChar A ^ n
  set k := m * N
  let t : Submonoid.powers (a * c) := ⟨(a * c) ^ k, k, rfl⟩
  refine ⟨n, ψ c z * (algebraMap A _ (a ^ k) *
    IsLocalization.mk' (Localization.Away (a * c)) (1 : A) t), ?_⟩
  rw [← IsLocalization.mk'_pow, IsLocalization.eq_mk'_iff_mul_eq]
  have h1 : R.liftMap c (ψ c z) = algebraMap R.A' (R.A'c c) (y ^ N) := by
    rw [← hz]
    exact (congrArg (fun φ : Localization.Away a →+* R.A'c c ↦ φ z) (R.ring_square c)).symm
  have h2 : ∀ x : A, R.liftMap c (algebraMap A _ x) = algebraMap A (R.A'c c) x := fun x ↦
    congrArg (fun φ : A →+* R.A'c c ↦ φ x) (R.liftMap_comp c)
  have h3 : R.liftMap c (IsLocalization.mk' (Localization.Away (a * c)) (1 : A) t) *
      algebraMap A (R.A'c c) ((a * c) ^ k) = 1 := by
    rw [← h2, ← map_mul, IsLocalization.mk'_spec, map_one, map_one]
  have hs : ((s ^ N : Submonoid.powers (algebraMap A R.A' c)) : R.A') =
      algebraMap A R.A' (c ^ k) := by
    rw [SubmonoidClass.coe_pow, ← hm, ← pow_mul, map_pow]
  rw [hs, map_mul, map_mul, h1, h2, ← IsScalarTower.algebraMap_apply]
  calc algebraMap R.A' (R.A'c c) (y ^ N) * (algebraMap A (R.A'c c) (a ^ k) *
        R.liftMap c (IsLocalization.mk' (Localization.Away (a * c)) (1 : A) t)) *
        algebraMap A (R.A'c c) (c ^ k)
      = algebraMap R.A' (R.A'c c) (y ^ N) * (R.liftMap c
        (IsLocalization.mk' (Localization.Away (a * c)) (1 : A) t) *
          algebraMap A (R.A'c c) ((a * c) ^ k)) := by
        rw [mul_pow, map_mul]; ring
    _ = _ := by rw [h3, mul_one]

variable (ha : a ≠ 0) (hc : algebraMap A R.A' c ≠ 0)

include hc in
theorem isDomain_A'c : IsDomain (R.A'c c) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hc)

/-- The radicial data over `A_{ac}` obtained by localizing `R` at `c`. -/
def away : RadicialData K A (a * c) :=
  letI : Algebra (Localization.Away (a * c)) (R.A'c c) := (R.liftMap c).toAlgebra
  { A' := R.A'c c
    isDomain := R.isDomain_A'c c hc
    isIntegrallyClosed := isIntegrallyClosed_of_isLocalization (R := R.A') (R.A'c c)
      (Submonoid.powers (algebraMap A R.A' c)) (powers_le_nonZeroDivisors_of_noZeroDivisors hc)
    tower := IsScalarTower.of_algebraMap_eq fun x ↦
      (congrArg (fun φ : A →+* R.A'c c ↦ φ x) (R.liftMap_comp c)).symm
    towerK := IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply K R.A' (R.A'c c),
        IsScalarTower.algebraMap_apply K A R.A', ← IsScalarTower.algebraMap_apply]
    finite := by
      have h1 : IsFinite (Spec.map (CommRingCat.ofHom
          (algebraMap (Localization.Away a) R.A'))) := by
        rw [IsFinite.SpecMap_iff]
        exact RingHom.finite_algebraMap.mpr R.finite
      have h2 : IsFinite (Spec.map (CommRingCat.ofHom (R.liftMap c))) :=
        MorphismProperty.of_isPullback (R.isPullback_away c).flip h1
      rw [IsFinite.SpecMap_iff] at h2
      exact h2
    surjective := MorphismProperty.of_isPullback (P := @Surjective) (R.isPullback_away c).flip
      R.surjective
    universallyInjective := MorphismProperty.of_isPullback (P := @UniversallyInjective)
      (R.isPullback_away c).flip R.universallyInjective
    pow_mem := R.pow_mem_away c }

end Away

end RadicialData

end WeilConjectures.TraceFormula.Finiteness


