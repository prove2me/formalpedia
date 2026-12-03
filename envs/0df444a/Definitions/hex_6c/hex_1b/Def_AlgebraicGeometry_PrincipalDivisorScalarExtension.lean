-- Prove2me | Definitions.hex_6c.hex_1b.Def_AlgebraicGeometry_PrincipalDivisorScalarExtension
-- name    : AlgebraicGeometry_PrincipalDivisorScalarExtension
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-02T22:17:42.328977+00:00
-- url     : https://prove2.me/theorems/6c1bc945-013d-5b47-8d3c-15cb76a73b0e
-- title:
--   Principal divisors under scalar extension
-- statement:
--   On a regular integral curve over an algebraically closed field, scalar extension preserves the coefficients of principal divisors at the lifted closed points.
-- source:
--   Stacks Project, Theorem 59.68.1 and Section 33.44, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_7a.hex_83.Def_AlgebraicGeometry_EtaleFieldUnitsGalois
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Theorems.hex_b6.hex_eb.Thm_AlgebraicGeometry_Scheme_exists_etale_H_zero_preimage_of_filtered_coefficients

noncomputable section

section

set_option synthInstance.maxHeartbeats 240000

set_option maxHeartbeats 750000

set_option linter.style.haveILetI false

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace PhilipponAffineSectionBaseChange

universe u

open scoped TensorProduct

/-- The map from the base ring to sections of a scheme over its spectrum. -/
noncomputable def scalar {R : Type u} [CommRing R] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of R)) : CommRingCat.of R ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ r.appTop

/-- The scalar map into the sections over an open subscheme. -/
noncomputable def openScalar {R : Type u} [CommRing R] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of R)) (U : X.Opens) : CommRingCat.of R ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ r.appLE ⊤ U le_top

/-- The canonical map on sections over an open is semilinear over the base map. -/
theorem openScalar_app {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {X Y : Scheme.{u}} (r : X ⟶ Spec (.of R)) (s : Y ⟶ Spec (.of S))
    (a : Y ⟶ X) (h : a ≫ r = s ≫ Spec.map (CommRingCat.ofHom φ)) (U : X.Opens) :
    openScalar r U ≫ a.app U = CommRingCat.ofHom φ ≫ openScalar s (a ⁻¹ᵁ U) := by
  calc
    _ = (Scheme.ΓSpecIso (.of R)).inv ≫ (a ≫ r).appLE ⊤ (a ⁻¹ᵁ U) le_top := by
      rw [openScalar, Category.assoc, a.app_eq_appLE, a.appLE_comp_appLE]
    _ = _ := by
      rw [h, Scheme.Hom.comp_appLE]
      change (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop ≫
        s.appLE ⊤ (a ⁻¹ᵁ U) le_top = _
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
      rfl

private theorem scalar_restriction {R : Type u} [CommRing R] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of R)) (U : X.Opens) :
    scalar (U.ι ≫ r) ≫ U.topIso.hom = openScalar r U := by
  let m := (homOfLE (le_top : U ≤ ⊤)).op
  have hι : U.ι.appTop ≫ U.topIso.hom = X.presheaf.map m := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← X.presheaf.map_comp]
    rfl
  have htop : r.appLE ⊤ ⊤ le_top = r.appTop := r.appLE_eq_app
  have ha : r.appTop ≫ X.presheaf.map m = r.appLE ⊤ U le_top := by
    rw [← htop]
    exact r.appLE_map _ m
  rw [scalar, openScalar, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, hι, ha]

/-- The section ring of the base change of an affine scheme is the pushout
of the original section ring and the new base ring. -/
theorem isPushout_sections {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {X Y : Scheme.{u}} [IsAffine X]
    (r : X ⟶ Spec (.of R)) (s : Y ⟶ Spec (.of S)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r) :
    IsPushout (CommRingCat.ofHom φ) (scalar r) (scalar s) a.appTop := by
  refine (isPushout_appTop_of_isPullback h).of_iso (Scheme.ΓSpecIso (.of R))
    (Scheme.ΓSpecIso (.of S)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  · simp [scalar]
  · simp [scalar]
  · simp

/-- On affine schemes the tensor-product comparison on sections sends
`1 ⊗ x` to the canonical pullback of `x`. -/
theorem exists_tensorEquiv_sections {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [IsAffine X]
    (r : X ⟶ Spec (.of R)) (s : Y ⟶ Spec (.of S)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap R S))) r) :
    letI : Algebra R Γ(X, ⊤) := (scalar r).hom.toAlgebra
    letI : Algebra S Γ(Y, ⊤) := (scalar s).hom.toAlgebra
    ∃ e : S ⊗[R] Γ(X, ⊤) ≃ₗ[S] Γ(Y, ⊤), ∀ x, e (1 ⊗ₜ x) = a.appTop x := by
  let : Algebra R Γ(X, ⊤) := (scalar r).hom.toAlgebra
  let : Algebra S Γ(Y, ⊤) := (scalar s).hom.toAlgebra
  let : Algebra Γ(X, ⊤) Γ(Y, ⊤) := a.appTop.hom.toAlgebra
  let : Algebra R Γ(Y, ⊤) := ((scalar s).hom.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S Γ(Y, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  have hp := isPushout_sections (algebraMap R S) r s a h
  let : IsScalarTower R Γ(X, ⊤) Γ(Y, ⊤) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hp.w)
  let : Algebra.IsPushout R S Γ(X, ⊤) Γ(Y, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp hp
  refine ⟨(Algebra.IsPushout.equiv R S Γ(X, ⊤) Γ(Y, ⊤)).toLinearEquiv, fun x => ?_⟩
  change Algebra.IsPushout.equiv R S Γ(X, ⊤) Γ(Y, ⊤) (1 ⊗ₜ x) = a.appTop x
  rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rfl

/-- The canonical tensor comparison also applies to sections on an affine
open and its inverse image under base change. -/
theorem exists_tensorEquiv_affineOpen {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of R)) (s : Y ⟶ Spec (.of S)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap R S))) r)
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI : Algebra R Γ((U : Scheme), ⊤) := (scalar (U.ι ≫ r)).hom.toAlgebra
    letI : Algebra S Γ(((a ⁻¹ᵁ U) : Scheme), ⊤) := (scalar ((a ⁻¹ᵁ U).ι ≫ s)).hom.toAlgebra
    ∃ e : S ⊗[R] Γ((U : Scheme), ⊤) ≃ₗ[S] Γ(((a ⁻¹ᵁ U) : Scheme), ⊤),
      ∀ x, e (1 ⊗ₜ x) = (a ∣_ U).appTop x := by
  let : IsAffine (U : Scheme) := hU
  exact exists_tensorEquiv_sections (U.ι ≫ r) ((a ⁻¹ᵁ U).ι ≫ s) (a ∣_ U)
    ((isPullback_morphismRestrict a U).paste_vert h.flip).flip

/-- The canonical section maps on an affine open and its inverse image
give the base-change pushout in section rings. -/
theorem isPushout_openSections {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {X Y : Scheme.{u}} (r : X ⟶ Spec (.of R)) (s : Y ⟶ Spec (.of S))
    (a : Y ⟶ X) (h : IsPullback s a (Spec.map (CommRingCat.ofHom φ)) r)
    (U : X.Opens) (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom φ) (openScalar r U) (openScalar s (a ⁻¹ᵁ U)) (a.app U) := by
  let : IsAffine (U : Scheme) := hU
  have hp := isPushout_sections φ (U.ι ≫ r) ((a ⁻¹ᵁ U).ι ≫ s) (a ∣_ U)
    ((isPullback_morphismRestrict a U).paste_vert h.flip).flip
  refine hp.of_iso (Iso.refl _) (Iso.refl _) U.topIso (a ⁻¹ᵁ U).topIso ?_ ?_ ?_ ?_
  · simp
  · simpa only [Iso.refl_hom, Category.id_comp] using scalar_restriction r U
  · simpa only [Iso.refl_hom, Category.id_comp] using scalar_restriction s (a ⁻¹ᵁ U)
  · rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Scheme.Hom.app_eq_appLE]

noncomputable abbrev openAlgebra {R : Type u} [CommRing R] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R Γ(X, U) :=
  (openScalar r U).hom.toAlgebra

noncomputable abbrev restrictedModule {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of S)) (V : Y.Opens) : Module R Γ(Y, V) :=
  letI := openAlgebra s V
  Module.compHom Γ(Y, V) (algebraMap R S)

theorem restrictedModule_isScalarTower {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of S)) (V : Y.Opens) :
    letI := openAlgebra s V
    letI := restrictedModule (R := R) s V
    IsScalarTower R S Γ(Y, V) := by
  let := openAlgebra s V
  let := restrictedModule (R := R) s V
  exact IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The section map from an open to its inverse image, linear over the original base. -/
noncomputable def openSectionsLinear {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of R)) (s : Y ⟶ Spec (.of S)) (a : Y ⟶ X)
    (h : a ≫ r = s ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) (U : X.Opens) :
    letI := openAlgebra r U
    letI := restrictedModule (R := R) s (a ⁻¹ᵁ U)
    Γ(X, U) →ₗ[R] Γ(Y, a ⁻¹ᵁ U) := by
  let := openAlgebra r U
  let := restrictedModule (R := R) s (a ⁻¹ᵁ U)
  let f := (a.app U).hom
  refine { f.toAddMonoidHom with map_smul' := fun k x => ?_ }
  change f (openScalar r U k * x) = openScalar s (a ⁻¹ᵁ U) (algebraMap R S k) * f x
  rw [map_mul]
  exact congrArg (· * f x) (ConcreteCategory.congr_hom (openScalar_app (algebraMap R S) r s a h U) k)

/-- Pulling back functions commutes with restricting them to a smaller open. -/
theorem openSectionsLinear_res {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of R)) (s : Y ⟶ Spec (.of S)) (a : Y ⟶ X)
    (h : a ≫ r = s ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))
    {U V : X.Opens} (i : V ≤ U) (x : Γ(X, U)) :
    openSectionsLinear r s a h V (X.presheaf.map (homOfLE i).op x) =
      Y.presheaf.map ((TopologicalSpace.Opens.map a.base).map (homOfLE i)).op
        (openSectionsLinear r s a h U x) :=
  ConcreteCategory.congr_hom (a.naturality (homOfLE i).op) x

/-- For an affine open the canonical linear map on sections is scalar extension. -/
theorem isBaseChange_openSectionsLinear {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of R)) (s : Y ⟶ Spec (.of S)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap R S))) r)
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := openAlgebra r U
    letI := openAlgebra s (a ⁻¹ᵁ U)
    letI := restrictedModule (R := R) s (a ⁻¹ᵁ U)
    letI := restrictedModule_isScalarTower (R := R) s (a ⁻¹ᵁ U)
    IsBaseChange S (openSectionsLinear r s a h.w.symm U) := by
  let V := a ⁻¹ᵁ U
  let : Algebra R Γ(X, U) := openAlgebra r U
  let : Algebra S Γ(Y, V) := openAlgebra s V
  let : Algebra Γ(X, U) Γ(Y, V) := (a.app U).hom.toAlgebra
  let : Algebra R Γ(Y, V) := ((openScalar s V).hom.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S Γ(Y, V) := IsScalarTower.of_algebraMap_eq' rfl
  have hp := isPushout_openSections (algebraMap R S) r s a h U hU
  let : IsScalarTower R Γ(X, U) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hp.w)
  let H : Algebra.IsPushout R S Γ(X, U) Γ(Y, V) := CommRingCat.isPushout_iff_isPushout.mp hp
  exact H.out

end PhilipponAffineSectionBaseChange
end


section
set_option autoImplicit false

namespace PhilipponDiscreteValuationDivisor

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The inclusion of units of a discrete valuation ring into its fraction field. -/
def includeUnits : Additive Rˣ →+ Additive Kˣ :=
  (Units.map (algebraMap R K).toMonoidHom).toAdditive

theorem injective_includeUnits : Function.Injective (includeUnits R K) :=
  Units.map_injective (IsFractionRing.injective R K)

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- The normalized order of a nonzero fraction. -/
noncomputable def order : Additive Kˣ →+ ℤ where
  toFun x := WithZero.log (Ring.ordFrac R (x.toMul : K))
  map_zero' := by
    change WithZero.log (Ring.ordFrac R (1 : K)) = 0
    rw [map_one, WithZero.log_one]
  map_add' x y := by
    change WithZero.log (Ring.ordFrac R ((x.toMul : K) * (y.toMul : K))) = _
    rw [map_mul, WithZero.log_mul ((map_ne_zero _).mpr x.toMul.ne_zero)
      ((map_ne_zero _).mpr y.toMul.ne_zero)]

private def uniformizerUnit {π : R} (hπ : Irreducible π) : Additive Kˣ :=
  Additive.ofMul (Units.mk0 (algebraMap R K π) (fun h =>
    hπ.ne_zero (IsFractionRing.injective R K (h.trans (map_zero _).symm))))

/-- A uniformizer maps to one under the normalized order. -/
theorem order_uniformizer {π : R} (hπ : Irreducible π) :
    order R K (uniformizerUnit R K hπ) = 1 := by
  change WithZero.log (Ring.ordFrac R (algebraMap R K π)) = 1
  rw [Ring.ordFrac_irreducible hπ, WithZero.log_exp]

theorem surjective_order : Function.Surjective (order R K) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  intro n
  exact ⟨n • uniformizerUnit R K hπ, by simp [order_uniformizer]⟩

/-- The kernel of the order consists exactly of the units of the valuation ring. -/
theorem exact_order : Function.Exact (includeUnits R K) (order R K) := by
  intro x
  change WithZero.log (Ring.ordFrac R (x.toMul : K)) = 0 ↔ x ∈ Set.range (includeUnits R K)
  have hne : Ring.ordFrac R (x.toMul : K) ≠ 0 := (map_ne_zero _).mpr x.toMul.ne_zero
  have hlog : WithZero.log (Ring.ordFrac R (x.toMul : K)) = 0 ↔
      Ring.ordFrac R (x.toMul : K) = 1 := by
    constructor
    · intro h
      simpa only [WithZero.exp_log hne, WithZero.exp_zero] using congrArg WithZero.exp h
    · intro h
      rw [h, WithZero.log_one]
  rw [hlog]
  constructor
  · intro h
    change (x.toMul : K) ∈ MonoidHom.mker (Ring.ordFrac R) at h
    rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at h
    obtain ⟨a, ha, he⟩ := h
    let hu : IsUnit a := ha
    refine ⟨Additive.ofMul hu.unit, Units.ext ?_⟩
    change algebraMap R K (hu.unit : R) = (x.toMul : K)
    rwa [IsUnit.unit_spec]
  · rintro ⟨a, rfl⟩
    change Ring.ordFrac R (algebraMap R K (a.toMul : R)) = 1
    exact Ring.ordFrac_of_isUnit a.toMul.isUnit

/-- A map of fraction fields preserves the order if the compatible map of
valuation rings carries a uniformizer to a uniformizer. -/
theorem order_map_of_irreducible
    {S L : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field L] [Algebra S L] [IsFractionRing S L] (f : R →+* S) (g : K →+* L)
    (h : ∀ a, g (algebraMap R K a) = algebraMap S L (f a))
    {π : R} (hπ : Irreducible π) (hπ' : Irreducible (f π)) (x : Additive Kˣ) :
    order S L ((Units.map g.toMonoidHom).toAdditive x) = order R K x := by
  let G := (Units.map g.toMonoidHom).toAdditive
  let y := uniformizerUnit R K hπ
  have hy : G y = uniformizerUnit S L hπ' := Units.ext (h π)
  have hu (a : Additive Rˣ) :
      G (includeUnits R K a) = includeUnits S L ((Units.map f.toMonoidHom).toAdditive a) :=
    Units.ext (h a.toMul)
  let n := order R K x
  have hzero : order R K (x - n • y) = 0 := by
    simp [n, y, order_uniformizer]
  obtain ⟨a, ha⟩ := (exact_order R K (x - n • y)).mp hzero
  have hx : x = includeUnits R K a + n • y := by rw [ha, sub_add_cancel]
  have hz : order S L (G (includeUnits R K a)) = 0 := by
    rw [hu]
    exact (exact_order S L _).mpr ⟨_, rfl⟩
  change order S L (G x) = n
  rw [hx, map_add, map_zsmul, map_add, map_zsmul, hz, hy,
    order_uniformizer S L hπ']
  simp

/-- A map of discrete valuation rings extending the maximal ideal to the
maximal ideal preserves normalized order on the fraction fields. -/
theorem order_map_of_map_maximalIdeal
    {S L : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field L] [Algebra S L] [IsFractionRing S L] (f : R →+* S) (g : K →+* L)
    (h : ∀ a, g (algebraMap R K a) = algebraMap S L (f a))
    (hmax : (IsLocalRing.maximalIdeal R).map f = IsLocalRing.maximalIdeal S) (x : Additive Kˣ) :
    order S L ((Units.map g.toMonoidHom).toAdditive x) = order R K x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ' : Irreducible (f π) := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    rw [← hmax, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  exact order_map_of_irreducible R K f g h hπ hπ' x

/-- Local unramified maps of DVRs preserve normalized order. -/
theorem order_map_of_formallyUnramified
    {S L : Type*} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field L] [Algebra S L] [IsFractionRing S L] (f : R →+* S) [IsLocalHom f] (g : K →+* L)
    (h : ∀ a, g (algebraMap R K a) = algebraMap S L (f a))
    (hft : f.EssFiniteType) (hu : f.FormallyUnramified) (x : Additive Kˣ) :
    order S L ((Units.map g.toMonoidHom).toAdditive x) = order R K x := by
  let : Algebra R S := f.toAlgebra
  let : Algebra.EssFiniteType R S := hft
  let : Algebra.FormallyUnramified R S := hu
  exact order_map_of_map_maximalIdeal R K f g h Algebra.FormallyUnramified.map_maximalIdeal x

end PhilipponDiscreteValuationDivisor
end


section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace PhilipponGenericDominance

lemma genericPoint_eq_of_dominant
    {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (q : X ⟶ S) [IsDominant q] : q (genericPoint X) = genericPoint S := by
  have h := (genericPoint_spec X).image q.continuous
  have hg : IsGenericPoint (q (genericPoint X)) (Set.univ : Set S) := by
    simpa only [Set.image_univ, q.denseRange.closure_range] using h
  exact hg.eq (genericPoint_spec S)

lemma genericFiber_inclusion
    {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (q : X ⟶ S) [IsDominant q] (η : S) (hη : IsGenericPoint η Set.univ) :
    IsDominant (q.fiberι η) := by
  have hηeq : η = genericPoint S := hη.eq (genericPoint_spec S)
  subst η
  constructor
  rw [denseRange_iff_closure_range]
  have hmem : genericPoint X ∈ Set.range (q.fiberι (genericPoint S)) := by
    refine ⟨(q.fiberHomeo (genericPoint S)).symm
      ⟨genericPoint X, genericPoint_eq_of_dominant q⟩, ?_⟩
    exact q.fiberι_fiberHomeo_symm _ _
  have hsub : ({genericPoint X} : Set X) ⊆ Set.range (q.fiberι (genericPoint S)) :=
    Set.singleton_subset_iff.mpr hmem
  have hcl : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  apply Set.eq_univ_of_forall
  intro x
  exact closure_mono hsub (hcl.symm ▸ Set.mem_univ x)

lemma of_recovered_generic_cover
    {C F Y X : Scheme.{u}} (e : C ⟶ Y) (f : Y ⟶ X) (a : C ⟶ F) (i : F ⟶ X)
    [Surjective a] [IsDominant i] (h : e ≫ f = a ≫ i) : IsDominant f := by
  haveI : IsDominant (e ≫ f) := by rw [h]; infer_instance
  exact IsDominant.of_comp e f

end PhilipponGenericDominance
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace PhilipponCurvePrincipalDivisor

universe u

private theorem eq_singleton_of_proper_irreducible_closed {T : Type*} [TopologicalSpace T]
    [IrreducibleSpace T] [QuasiSober T] [T0Space T]
    (hT : topologicalKrullDim T ≤ 1) {s : Set T} (hs : IsClosed s) (hi : IsIrreducible s)
    (hne : s ≠ Set.univ) : ∃ x, s = {x} := by
  let A : IrreducibleCloseds T := ⟨s, hi, hs⟩
  let B : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  have hAB : A < B := lt_of_le_of_ne (Set.subset_univ _) (fun e =>
    hne (congrArg IrreducibleCloseds.carrier e))
  let x := hi.genericPoint
  have hx : IsGenericPoint x s := hi.isGenericPoint_genericPoint hs
  refine ⟨x, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hx.mem)⟩
  intro y hy
  apply Set.mem_singleton_iff.mpr
  let C : IrreducibleCloseds T := ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hCA : C ≤ A := closure_minimal (Set.singleton_subset_iff.mpr hy) hs
  by_contra hxy
  have hCA' : C < A := lt_of_le_of_ne hCA (fun e => hxy
    ((show IsGenericPoint y s from congrArg IrreducibleCloseds.carrier e).eq hx))
  let chain : LTSeries (IrreducibleCloseds T) :=
    ((RelSeries.singleton _ B).cons A (by simpa using hAB)).cons C (by simpa using hCA')
  have hlen : (2 : WithBot ℕ∞) ≤ topologicalKrullDim T := by
    simpa [chain, topologicalKrullDim] using Order.LTSeries.length_le_krullDim chain
  exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (hlen.trans hT)

/-- A proper closed subset of an integral Noetherian curve is finite. -/
theorem finite_of_isClosed_ne_univ {T : Type*} [TopologicalSpace T]
    [IrreducibleSpace T] [QuasiSober T] [T0Space T] [NoetherianSpace T]
    (hT : topologicalKrullDim T ≤ 1) {s : Set T} (hs : IsClosed s) (hne : s ≠ Set.univ) :
    s.Finite := by
  obtain ⟨S, hSf, hSc, hSi, hsS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [hsS, Set.sUnion_eq_biUnion]
  refine hSf.biUnion (fun t ht => ?_)
  have hts : t ⊆ s := hsS.symm ▸ Set.subset_sUnion_of_mem ht
  have hne' : t ≠ Set.univ := fun he => hne (Set.eq_univ_of_univ_subset (he ▸ hts))
  obtain ⟨x, rfl⟩ := eq_singleton_of_proper_irreducible_closed hT (hSc t ht) (hSi t ht) hne'
  exact Set.finite_singleton x

/-- On an integral curve, every point distinct from the generic point is closed. -/
theorem isClosed_singleton_of_ne_genericPoint {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) {x : X} (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  have hne : closure ({x} : Set X) ≠ Set.univ := fun e =>
    hx ((show IsGenericPoint x Set.univ from e).eq (genericPoint_spec X))
  obtain ⟨y, hy⟩ := eq_singleton_of_proper_irreducible_closed hX isClosed_closure
    isIrreducible_singleton.closure hne
  have hxy : x = y := Set.mem_singleton_iff.mp (hy ▸ subset_closure (Set.mem_singleton x))
  rw [hxy, ← hy]
  exact isClosed_closure

private theorem coheight_eq_one_of_ne_genericPoint {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) {x : X} (hx : x ≠ genericPoint X) :
    Order.coheight x = 1 := by
  have hle : ((Order.coheight x : ℕ∞) : WithBot ℕ∞) ≤ 1 :=
    ((Order.coheight_le_krullDim x).trans_eq
      (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm).trans hX
  have hn : Order.coheight x ≠ 0 := by
    let : PartialOrder X := specializationOrder X
    intro h
    exact hx ((Order.coheight_eq_zero.mp h).eq_of_le (genericPoint_specializes x))
  exact le_antisymm (WithBot.coe_le_coe.mp hle) (Order.one_le_iff_ne_zero.mpr hn)

/-- A rational function on an integral Noetherian curve has only finitely
many nonzero orders. -/
theorem finite_support_ord (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1) (f : X.functionField) :
    (Function.support (X.ord f)).Finite := by
  by_cases hf : f = 0
  · subst f
    simp
  obtain ⟨U, _, g, hU, hg, hu⟩ := exists_isUnit_germ_eq X f hf
  let : Nonempty U := hU
  let x := Classical.choice hU
  have hne : (U : Set X)ᶜ ≠ Set.univ := fun e =>
    (show x.val ∉ (U : Set X)ᶜ from not_not_intro x.property) (e.symm ▸ Set.mem_univ x.val)
  refine (finite_of_isClosed_ne_univ hX U.isOpen.isClosed_compl hne).subset ?_
  intro y hy hyU
  exact hy (hg ▸ X.ord_of_isUnit hu hyU)

/-- Principal divisor on the closed points of an integral Noetherian curve. -/
noncomputable def principalDivisor (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1) :
    Additive X.functionFieldˣ →+ (closedPoints X →₀ ℤ) where
  toFun f := Finsupp.ofSupportFinite (fun z => X.ord (f.toMul : X.functionField) z.val)
    ((finite_support_ord X hX f.toMul).preimage Subtype.val_injective.injOn)
  map_zero' := by
    ext z
    change X.ord 1 z.val = 0
    have h := X.ord_mul (x := z.val) (f := 1) (g := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  map_add' f g := by
    ext z
    exact X.ord_mul f.toMul.ne_zero g.toMul.ne_zero

/-- The coefficient at a codimension-one DVR point is its normalized local order. -/
theorem principalDivisor_apply (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1) (z : closedPoints X)
    [IsDiscreteValuationRing (X.presheaf.stalk z.val)]
    (hz : Order.coheight z.val = 1) (f : Additive X.functionFieldˣ) :
    principalDivisor X hX f z =
      PhilipponDiscreteValuationDivisor.order (X.presheaf.stalk z.val) X.functionField f := by
  change X.ord (f.toMul : X.functionField) z.val = WithZero.log _
  rw [X.ord_eq_unzero_ordHom hz f.toMul.ne_zero]
  exact WithZero.toAdd_unzero_eq_log _

/-- The generic stalk map of a dominant morphism of integral schemes. -/
noncomputable def pullbackFunctionField {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] : X.functionField →+* Y.functionField :=
  (X.presheaf.stalkSpecializes
    (specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant f)) ≫
      f.stalkMap (genericPoint Y)).hom

theorem pullbackFunctionField_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {f g : Y ⟶ X} [IsDominant f] [IsDominant g] (h : f = g) :
    pullbackFunctionField f = pullbackFunctionField g := by subst g; rfl

/-- Pullback of rational functions respects composition of dominant maps. -/
theorem pullbackFunctionField_comp {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Z] (g : Z ⟶ Y) (f : Y ⟶ X) [IsDominant g] [IsDominant f] :
    pullbackFunctionField (g ≫ f) = (pullbackFunctionField g).comp (pullbackFunctionField f) := by
  let e : f (genericPoint Y) ⤳ genericPoint X :=
    specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant f)
  let d : g (genericPoint Z) ⤳ genericPoint Y :=
    specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant g)
  let c : (g ≫ f) (genericPoint Z) ⤳ genericPoint X :=
    specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant (g ≫ f))
  have h : X.presheaf.stalkSpecializes c ≫ (g ≫ f).stalkMap (genericPoint Z) =
      (X.presheaf.stalkSpecializes e ≫ f.stalkMap (genericPoint Y)) ≫
        (Y.presheaf.stalkSpecializes d ≫ g.stalkMap (genericPoint Z)) := by
    rw [Scheme.Hom.stalkMap_comp, Category.assoc, ← f.stalkSpecializes_stalkMap_assoc,
      X.presheaf.stalkSpecializes_comp_assoc]
  exact congrArg CommRingCat.Hom.hom h

/-- The pullback on function fields commutes with the maps out of the local rings. -/
theorem pullbackFunctionField_algebraMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (y : Y) (a : X.presheaf.stalk (f y)) :
    pullbackFunctionField f (algebraMap (X.presheaf.stalk (f y)) X.functionField a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (f.stalkMap y a) := by
  let e : f (genericPoint Y) ⤳ genericPoint X :=
    specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant f)
  change f.stalkMap (genericPoint Y) (X.presheaf.stalkSpecializes e
      (X.presheaf.stalkSpecializes (genericPoint_specializes (f y)) a)) =
    Y.presheaf.stalkSpecializes (genericPoint_specializes y) (f.stalkMap y a)
  rw [← CommRingCat.comp_apply (X.presheaf.stalkSpecializes (genericPoint_specializes (f y)))
    (X.presheaf.stalkSpecializes e), X.presheaf.stalkSpecializes_comp]
  exact f.stalkSpecializes_stalkMap_apply (genericPoint Y) y (genericPoint_specializes y) a

/-- Pullback of a global function agrees with pullback on function fields. -/
theorem pullbackFunctionField_appTop {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (a : Γ(X, ⊤)) :
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    pullbackFunctionField f (X.germToFunctionField ⊤ a) = Y.germToFunctionField ⊤ (f.appTop a) := by
  let z := genericPoint Y
  change f.stalkMap z (X.presheaf.stalkSpecializes
    (specializes_of_eq (PhilipponGenericDominance.genericPoint_eq_of_dominant f))
      (X.presheaf.germ ⊤ (genericPoint X) trivial a)) = Y.presheaf.germ ⊤ z trivial (f.appTop a)
  rw [X.presheaf.germ_stalkSpecializes_apply]
  exact f.germ_stalkMap_apply ⊤ z trivial a

/-- Principal divisor coefficients are preserved under an unramified
pullback at closed points whose local rings are discrete valuation rings. -/
theorem principalDivisor_pullback_apply {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [NoetherianSpace X] [NoetherianSpace Y]
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType f] [FormallyUnramified f]
    (y : closedPoints Y) (hy : IsClosed ({f y.val} : Set X))
    [IsDiscreteValuationRing (X.presheaf.stalk (f y.val))]
    [IsDiscreteValuationRing (Y.presheaf.stalk y.val)]
    (hxf : Order.coheight (f y.val) = 1) (hyf : Order.coheight y.val = 1)
    (a : Additive X.functionFieldˣ) :
    principalDivisor Y hY ((Units.map (pullbackFunctionField f).toMonoidHom).toAdditive a) y =
      principalDivisor X hX a ⟨f y.val, hy⟩ := by
  rw [principalDivisor_apply Y hY y hyf, principalDivisor_apply X hX ⟨f y.val, hy⟩ hxf]
  exact PhilipponDiscreteValuationDivisor.order_map_of_formallyUnramified
    (X.presheaf.stalk (f y.val)) X.functionField (f.stalkMap y.val).hom
    (pullbackFunctionField f) (pullbackFunctionField_algebraMap f y.val)
    (LocallyOfFiniteType.stalkMap f y.val) (FormallyUnramified.stalkMap f y.val) a

/-- At a DVR point, order zero characterizes rational units that are
represented by an invertible regular function near the point. -/
theorem order_eq_zero_iff_exists_unit_on_open (X : Scheme.{u}) [IsIntegral X]
    (z : X) [IsDiscreteValuationRing (X.presheaf.stalk z)] (a : Additive X.functionFieldˣ) :
    PhilipponDiscreteValuationDivisor.order (X.presheaf.stalk z) X.functionField a = 0 ↔
      ∃ (U : X.Opens) (_ : z ∈ U) (_ : Nonempty U) (b : Γ(X, U)),
        IsUnit b ∧ X.germToFunctionField U b = (a.toMul : X.functionField) := by
  let R := X.presheaf.stalk z
  let K := X.functionField
  have hExact := PhilipponDiscreteValuationDivisor.exact_order R K a
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hExact.mp h
    obtain ⟨U, hzU, b, hb⟩ := X.presheaf.exists_germ_eq (c.toMul : R)
    let V := X.basicOpen b
    have hzV : z ∈ V := by
      rw [X.mem_basicOpen b z hzU, hb]
      exact c.toMul.isUnit
    let : Nonempty V := ⟨⟨z, hzV⟩⟩
    let b' := X.presheaf.map (X.basicOpen_le b).hom.op b
    refine ⟨V, hzV, inferInstance, b', X.toRingedSpace.isUnit_res_basicOpen b, ?_⟩
    rw [← X.algebraMap_germ_eq_germToFunctionField hzV,
      X.presheaf.germ_res_apply (X.basicOpen_le b).hom z hzV, hb]
    exact congrArg (fun d : Additive Kˣ => (d.toMul : K)) hc
  · rintro ⟨U, hz, hU, b, hunit, hb⟩
    let : Nonempty U := hU
    let c := Units.map (X.presheaf.germ U z hz).hom.toMonoidHom hunit.unit
    refine hExact.mpr ⟨Additive.ofMul c, Units.ext ?_⟩
    change algebraMap R K ((X.presheaf.germ U z hz) (hunit.unit : Γ(X, U))) = (a.toMul : K)
    rw [IsUnit.unit_spec, X.algebraMap_germ_eq_germToFunctionField hz, hb]

local instance (X : Scheme.{u}) [IsIntegral X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, trivial⟩⟩

/-- Invertible rational functions represented by regular units near every
point glue to a single global regular unit. -/
theorem exists_global_unit_of_locally_represented (X : Scheme.{u}) [IsIntegral X]
    (a : X.functionFieldˣ) (h : ∀ z : X,
      ∃ (U : X.Opens) (_ : z ∈ U) (_ : Nonempty U) (b : Γ(X, U)),
        IsUnit b ∧ X.germToFunctionField U b = (a : X.functionField)) :
    ∃ (b : Γ(X, ⊤)), IsUnit b ∧ X.germToFunctionField ⊤ b = (a : X.functionField) := by
  choose U hm hnp b hunit heq using h
  let : ∀ z : X, Nonempty (U z) := hnp
  let i (z : X) : U z ⟶ ⊤ := homOfLE le_top
  have hcover : (⊤ : X.Opens) ≤ iSup U := fun z _ => Opens.mem_iSup.mpr ⟨z, hm z⟩
  have hc : TopCat.Presheaf.IsCompatible X.presheaf U b := by
    intro x y
    apply TopCat.Presheaf.section_ext X.sheaf (U x ⊓ U y)
    intro z hz
    have hx : z ∈ U x := hz.1
    have hy : z ∈ U y := hz.2
    change X.presheaf.germ (U x ⊓ U y) z hz (X.presheaf.map ((U x).infLELeft (U y)).op (b x)) =
      X.presheaf.germ (U x ⊓ U y) z hz (X.presheaf.map ((U x).infLERight (U y)).op (b y))
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    apply IsFractionRing.injective (X.presheaf.stalk z) X.functionField
    rw [X.algebraMap_germ_eq_germToFunctionField hx, X.algebraMap_germ_eq_germToFunctionField hy,
      heq x, heq y]
  obtain ⟨c, hc, _⟩ := X.sheaf.existsUnique_gluing' U ⊤ i hcover b hc
  let d : Γ(X, ⊤) := c
  have hd (z : X) : X.presheaf.map (i z).op d = b z := hc z
  refine ⟨d, X.toRingedSpace.isUnit_of_isUnit_germ ⊤ d (fun z hz => ?_), ?_⟩
  · change IsUnit (X.presheaf.germ ⊤ z hz d)
    rw [← X.presheaf.germ_res_apply (i z) z (hm z), hd z]
    exact (hunit z).map (X.presheaf.germ (U z) z (hm z)).hom
  · let z := genericPoint X
    calc
      X.germToFunctionField ⊤ d = X.germToFunctionField (U z) (X.presheaf.map (i z).op d) :=
        (X.presheaf.germ_res_apply (i z) z (hm z) d).symm
      _ = (a : X.functionField) := by rw [hd z, heq z]

/-- Global regular units embed into the rational units. -/
noncomputable def includeGlobalUnits (X : Scheme.{u}) [IsIntegral X] :
    Additive (Γ(X, ⊤)ˣ) →+ Additive X.functionFieldˣ :=
  (Units.map (X.germToFunctionField ⊤).hom.toMonoidHom).toAdditive

theorem injective_includeGlobalUnits (X : Scheme.{u}) [IsIntegral X] :
    Function.Injective (includeGlobalUnits X) :=
  Units.map_injective (X.germToFunctionField_injective ⊤)

/-- The kernel of the principal divisor on an integral Noetherian curve
with DVR local rings at its closed points is the group of global units. -/
theorem exact_principalDivisor (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1)
    (hDVR : ∀ z : X, z ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk z)) :
    Function.Exact (includeGlobalUnits X) (principalDivisor X hX) := by
  intro a
  constructor
  · intro ha
    have hlocal (z : X) : ∃ (U : X.Opens) (_ : z ∈ U) (_ : Nonempty U) (b : Γ(X, U)),
        IsUnit b ∧ X.germToFunctionField U b = (a.toMul : X.functionField) := by
      by_cases hz : z = genericPoint X
      · subst z
        obtain ⟨U, _, b, hU, hb, hu⟩ := exists_isUnit_germ_eq X _ a.toMul.ne_zero
        let : Nonempty U := hU
        exact ⟨U, ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU),
          hU, b, hu, hb⟩
      · let x : closedPoints X := ⟨z, isClosed_singleton_of_ne_genericPoint hX hz⟩
        let : IsDiscreteValuationRing (X.presheaf.stalk z) := hDVR z hz
        apply (order_eq_zero_iff_exists_unit_on_open X z a).mp
        rw [← principalDivisor_apply X hX x (coheight_eq_one_of_ne_genericPoint hX hz), ha]
        rfl
    obtain ⟨b, hu, hb⟩ := exists_global_unit_of_locally_represented X a.toMul hlocal
    refine ⟨Additive.ofMul hu.unit, Units.ext ?_⟩
    change X.germToFunctionField ⊤ (hu.unit : Γ(X, ⊤)) = (a.toMul : X.functionField)
    rwa [IsUnit.unit_spec]
  · rintro ⟨b, rfl⟩
    ext z
    exact X.ord_of_isUnit b.toMul.isUnit (show z.val ∈ (⊤ : X.Opens) from trivial)

/-- A regular local ring at a nongeneric point of an integral curve is a DVR. -/
theorem discreteValuationRing_of_regular {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X ≤ 1) (z : X) (hz : z ≠ genericPoint X)
    (hreg : IsRegularLocalRing (X.presheaf.stalk z)) :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  let : IsRegularLocalRing (X.presheaf.stalk z) := hreg
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (X.presheaf.stalk z)).mp hreg
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_one_of_ne_genericPoint hX hz] at h
  exact_mod_cast h

/-- The divisor sequence is exact at the rational units on a regular
integral Noetherian curve. -/
theorem exact_principalDivisor_of_regular (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X ≤ 1)
    (hreg : ∀ z : X, IsRegularLocalRing (X.presheaf.stalk z)) :
    Function.Exact (includeGlobalUnits X) (principalDivisor X hX) :=
  exact_principalDivisor X hX (fun z hz => discreteValuationRing_of_regular hX z hz (hreg z))

/-- The generic point of an integral curve of dimension one is not closed. -/
theorem genericPoint_not_closed_of_dim_one {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X = 1) : ¬ IsClosed ({genericPoint X} : Set X) := by
  intro h
  have he : ({genericPoint X} : Set X) = Set.univ := h.closure_eq.symm.trans (genericPoint_closure X)
  let : Subsingleton X := Set.subsingleton_univ_iff.mp (he ▸ Set.subsingleton_singleton)
  have hd := topologicalKrullDim_zero_of_discreteTopology X
  rw [hX] at hd
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) hd

/-- Closed points on an integral curve have codimension one. Their regular
local rings are discrete valuation rings. -/
theorem coheight_and_dvr_of_closed {X : Scheme.{u}} [IsIntegral X]
    (hX : topologicalKrullDim X = 1) (x : X) (hx : IsClosed ({x} : Set X))
    (hreg : IsRegularLocalRing (X.presheaf.stalk x)) :
    Order.coheight x = 1 ∧ IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have hn : x ≠ genericPoint X := fun e => genericPoint_not_closed_of_dim_one hX (e ▸ hx)
  exact ⟨coheight_eq_one_of_ne_genericPoint hX.le hn,
    discreteValuationRing_of_regular hX.le x hn hreg⟩

/-- Principal divisor coefficients are unchanged by pullback along an
unramified dominant morphism of regular integral curves. -/
theorem principalDivisor_pullback_apply_of_regular {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [NoetherianSpace X] [NoetherianSpace Y]
    (hX : topologicalKrullDim X = 1) (hY : topologicalKrullDim Y = 1)
    (hrX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (hrY : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType f] [FormallyUnramified f]
    (y : closedPoints Y) (hy : IsClosed ({f y.val} : Set X)) (a : Additive X.functionFieldˣ) :
    principalDivisor Y hY.le ((Units.map (pullbackFunctionField f).toMonoidHom).toAdditive a) y =
      principalDivisor X hX.le a ⟨f y.val, hy⟩ := by
  have hy' : y.val ≠ genericPoint Y := fun e => genericPoint_not_closed_of_dim_one hY (e ▸ y.property)
  have hf' : f y.val ≠ genericPoint X := fun e => genericPoint_not_closed_of_dim_one hX (e ▸ hy)
  let : IsDiscreteValuationRing (X.presheaf.stalk (f y.val)) :=
    discreteValuationRing_of_regular hX.le (f y.val) hf' (hrX _)
  let : IsDiscreteValuationRing (Y.presheaf.stalk y.val) :=
    discreteValuationRing_of_regular hY.le y.val hy' (hrY _)
  exact principalDivisor_pullback_apply hX.le hY.le f y hy
    (coheight_eq_one_of_ne_genericPoint hX.le hf') (coheight_eq_one_of_ne_genericPoint hY.le hy') a

/-- Every divisor on a regular integral Noetherian curve of dimension one
is principal in a neighborhood of each point. -/
theorem exists_principalDivisor_eq_on_open (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    [NoetherianSpace X] (hX : topologicalKrullDim X = 1)
    (hreg : ∀ z : X, IsRegularLocalRing (X.presheaf.stalk z)) (d : closedPoints X →₀ ℤ) (z : X) :
    ∃ (a : Additive X.functionFieldˣ) (U : X.Opens), z ∈ U ∧
      ∀ x : closedPoints X, x.val ∈ U → principalDivisor X hX.le a x = d x := by
  classical
  have hgeneric := genericPoint_not_closed_of_dim_one hX
  have hchoose : ∃ a : Additive X.functionFieldˣ, ∀ x : closedPoints X, x.val = z →
      principalDivisor X hX.le a x = d x := by
    by_cases hz : IsClosed ({z} : Set X)
    · have hzne : z ≠ genericPoint X := fun e => hgeneric (e ▸ hz)
      let x : closedPoints X := ⟨z, hz⟩
      let : IsDiscreteValuationRing (X.presheaf.stalk z) :=
        discreteValuationRing_of_regular hX.le z hzne (hreg z)
      obtain ⟨a, ha⟩ := PhilipponDiscreteValuationDivisor.surjective_order
        (X.presheaf.stalk z) X.functionField (d x)
      refine ⟨a, fun y hy => ?_⟩
      rw [show y = x from Subtype.ext hy, principalDivisor_apply X hX.le x
        (coheight_eq_one_of_ne_genericPoint hX.le hzne), ha]
    · exact ⟨0, fun x hx => (hz (hx ▸ x.property)).elim⟩
  obtain ⟨a, ha⟩ := hchoose
  let e := principalDivisor X hX.le a - d
  let S : Set X := ⋃ x ∈ e.support, {x.val}
  have hS : IsClosed S := isClosed_biUnion_finset (fun x _ => x.property)
  have hm (w : X) : w ∈ S ↔ ∃ x : closedPoints X, x ∈ e.support ∧ w = x.val := by
    simp [S]
  refine ⟨a, ⟨Sᶜ, hS.isOpen_compl⟩, ?_, ?_⟩
  · intro hz
    obtain ⟨x, hx, hxz⟩ := (hm z).mp hz
    exact (Finsupp.mem_support_iff.mp hx) (sub_eq_zero.mpr (ha x hxz.symm))
  · intro x hx
    by_contra hne
    have hmem : x ∈ e.support := Finsupp.mem_support_iff.mpr (sub_ne_zero.mpr hne)
    exact hx ((hm x.val).mpr ⟨x, hmem, rfl⟩)

end PhilipponCurvePrincipalDivisor
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct
open PhilipponCurvePrincipalDivisor (coheight_and_dvr_of_closed principalDivisor
  principalDivisor_apply pullbackFunctionField pullbackFunctionField_algebraMap)

namespace PhilipponClosedPointScalarExtension

universe u

private theorem map_isMaximal_of_rational {K E A B : Type u} [Field K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [Algebra E B] [Algebra A B]
    [IsScalarTower K E B] [IsScalarTower K A B] [Algebra.IsPushout K E A B]
    (p : Ideal A) [p.IsMaximal] (h : Function.Surjective (algebraMap K (A ⧸ p))) :
    (p.map (algebraMap A B)).IsMaximal := by
  let e := Algebra.IsPushout.equiv K E A B
  let J := p.map (Algebra.TensorProduct.includeRight (R := K) (A := E))
  have hmap : p.map (algebraMap A B) = J.map e.toRingHom := by
    change p.map (algebraMap A B) = (p.map
      (Algebra.TensorProduct.includeRight (R := K) (A := E)).toRingHom).map e.toRingHom
    rw [Ideal.map_map]
    congr 1
    ext t
    change algebraMap A B t = e (1 ⊗ₜ[K] t)
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  let e₀ : (A ⧸ p) ≃ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ p))
    ⟨(algebraMap K (A ⧸ p)).injective, h⟩).symm
  let e₁ := (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e₀).trans
    (Algebra.TensorProduct.rid K E E)
  let e₂ := Ideal.quotientEquiv J (p.map (algebraMap A B)) e.toRingEquiv hmap
  let i : E ≃+* B ⧸ p.map (algebraMap A B) := e₁.symm.toRingEquiv.trans
    ((Algebra.TensorProduct.tensorQuotientEquiv (R := K) E A E p).toRingEquiv.trans e₂)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr (i.symm.isField (Field.toIsField E))

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
  {X Y : Scheme.{u}} (r : X ⟶ Spec (.of K)) [LocallyOfFiniteType r]
  (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
  (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K E))) r)

include h in
/-- The fiber of a scalar extension over a rational closed point is the
spectrum of the extended field. -/
theorem isIso_fiberStructure (x : closedPoints X) :
    IsIso (a.fiberι x.val ≫ s) := by
  let i := X.fromSpecResidueField x.val
  have hr : IsIso (i ≫ r) := by
    rw [← SpecMap_residueFieldIsoBase_inv r x.val x.property]
    infer_instance
  exact ((IsPullback.of_hasPullback a i).paste_horiz h).isIso_fst_of_isIso

include h in
/-- Over a closed point of a scheme of finite type over an algebraically
closed field, scalar extension extends the maximal ideal of the local ring
to the maximal ideal of the new local ring. -/
theorem map_maximalIdeal (y : Y) (hy : IsClosed ({a y} : Set X)) :
    (IsLocalRing.maximalIdeal (X.presheaf.stalk (a y))).map (a.stalkMap y).hom =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := by
  obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := a y) (U := ⊤) trivial
  let : IsAffineHom a := MorphismProperty.of_isPullback h inferInstance
  let V := a ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage a
  let yc : V := ⟨y, hyU⟩
  let xc : U := ⟨a y, hyU⟩
  let A := Γ(X, U)
  let B := Γ(Y, V)
  let p := (hU.primeIdealOf xc).asIdeal
  let q := (hV.primeIdealOf yc).asIdeal
  let : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed xc hy
  let : q.IsPrime := (hV.primeIdealOf yc).isPrime
  let : Algebra K A := PhilipponAffineSectionBaseChange.openAlgebra r U
  let : Algebra E B := PhilipponAffineSectionBaseChange.openAlgebra s V
  let : Algebra K B := ((algebraMap E B).comp (algebraMap K E)).toAlgebra
  let : Algebra A B := (a.app U).hom.toAlgebra
  let : IsScalarTower K E B := IsScalarTower.of_algebraMap_eq' rfl
  have H := PhilipponAffineSectionBaseChange.isPushout_openSections (algebraMap K E) r s a h U hU
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom H.w)
  let : Algebra.IsPushout K E A B := CommRingCat.isPushout_iff_isPushout.mp H
  let : Algebra.FiniteType K A := by
    change (PhilipponAffineSectionBaseChange.openScalar r U).hom.FiniteType
    rw [PhilipponAffineSectionBaseChange.openScalar, CommRingCat.hom_comp]
    exact (r.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).surjective)
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let : Module.Finite K (A ⧸ p) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ p)
  have hres := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := A ⧸ p)).surjective
  have hmax := map_isMaximal_of_rational (E := E) (B := B) p hres
  have hcomp : q.comap (algebraMap A B) = p := by
    have hcomp := IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hyU
    change q.comap (a.app U).hom = p
    rw [a.app_eq_appLE]
    exact congrArg PrimeSpectrum.asIdeal hcomp
  have he : p.map (algebraMap A B) = q := hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    (Ideal.map_le_iff_le_comap.mpr hcomp.ge)
  let : Algebra A (X.presheaf.stalk (a y)) := (X.presheaf.germ U (a y) hyU).hom.toAlgebra
  let : Algebra B (Y.presheaf.stalk y) := (Y.presheaf.germ V y hyU).hom.toAlgebra
  let : IsLocalization.AtPrime (X.presheaf.stalk (a y)) p := hU.isLocalization_stalk xc
  let : IsLocalization.AtPrime (Y.presheaf.stalk y) q := hV.isLocalization_stalk yc
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (X.presheaf.stalk (a y)),
    ← IsLocalization.AtPrime.map_eq_maximalIdeal q (Y.presheaf.stalk y), ← he]
  simp only [Ideal.map_map]
  exact congrArg (fun m : Γ(X, U) ⟶ Y.presheaf.stalk y => p.map m.hom)
    (a.germ_stalkMap U y hyU)

include h in
/-- Each closed point of the original scheme has a unique closed point
above it after scalar extension. -/
theorem existsUnique_closedPoint (x : closedPoints X) :
    ∃! y : closedPoints Y, a y.val = x.val := by
  let : IsIso (a.fiberι x.val ≫ s) := isIso_fiberStructure r s a h x
  let e := asIso (a.fiberι x.val ≫ s)
  let ρ := a.fiberHomeo x.val
  let z : a.fiber x.val := e.inv (default : PrimeSpectrum E)
  let : Subsingleton (a.fiber x.val) :=
    e.hom.homeomorph.injective.subsingleton
  let : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  let : IsClosedImmersion (a.fiberι x.val) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst a (X.fromSpecResidueField x.val)))
  have hz : IsClosed ({z} : Set (a.fiber x.val)) := by
    have he : ({z} : Set (a.fiber x.val)) = Set.univ :=
      Set.eq_univ_of_forall (fun w => Set.mem_singleton_iff.mpr (Subsingleton.elim w z))
    rw [he]
    exact isClosed_univ
  have hc : IsClosed ({a.fiberι x.val z} : Set Y) := by
    simpa only [Set.image_singleton] using (a.fiberι x.val).isClosedMap _ hz
  refine ⟨⟨a.fiberι x.val z, hc⟩, (ρ z).property, ?_⟩
  intro y hy
  let w := ρ.symm ⟨y.val, hy⟩
  have hw : a.fiberι x.val w = y.val := a.fiberι_fiberHomeo_symm x.val ⟨y.val, hy⟩
  exact Subtype.ext (hw.symm.trans (congrArg (a.fiberι x.val) (Subsingleton.elim w z)))

/-- Base change sends a closed point to its unique lift over the extended field. -/
noncomputable def liftClosedPoint : closedPoints X ↪ closedPoints Y where
  toFun x := (existsUnique_closedPoint r s a h x).exists.choose
  inj' := by
    intro x y he
    apply Subtype.ext
    exact ((existsUnique_closedPoint r s a h x).exists.choose_spec).symm.trans
      ((congrArg (fun z : closedPoints Y => a z.val) he).trans
        (existsUnique_closedPoint r s a h y).exists.choose_spec)

theorem liftClosedPoint_over (x : closedPoints X) :
    a (liftClosedPoint r s a h x).val = x.val :=
  (existsUnique_closedPoint r s a h x).exists.choose_spec

/-- Scalar extension sends each point divisor to its lift with the same coefficient. -/
noncomputable def pullbackDivisors : (closedPoints X →₀ ℤ) →+ (closedPoints Y →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (liftClosedPoint r s a h)

theorem pullbackDivisors_single (x : closedPoints X) (n : ℤ) :
    pullbackDivisors r s a h (Finsupp.single x n) =
      Finsupp.single (liftClosedPoint r s a h x) n :=
  Finsupp.mapDomain_single

theorem sum_pullbackDivisors (d : closedPoints X →₀ ℤ) :
    (pullbackDivisors r s a h d).sum (fun _ n => n) = d.sum (fun _ n => n) :=
  Finsupp.sum_mapDomain_index_addMonoidHom (fun _ => AddMonoidHom.id ℤ)

/-- At a point lying over a closed point, pullback reads the original coefficient. -/
theorem pullbackDivisors_apply_of_closed (d : closedPoints X →₀ ℤ) (y : closedPoints Y)
    (hy : IsClosed ({a y.val} : Set X)) :
    pullbackDivisors r s a h d y = d ⟨a y.val, hy⟩ := by
  let x : closedPoints X := ⟨a y.val, hy⟩
  have he : liftClosedPoint r s a h x = y :=
    (existsUnique_closedPoint r s a h x).unique (liftClosedPoint_over r s a h x) rfl
  exact (congrArg (Finsupp.mapDomain (liftClosedPoint r s a h) d) he).symm.trans
    (Finsupp.mapDomain_apply (liftClosedPoint r s a h).injective d x)

/-- A pulled-back divisor is supported over closed points of the original scheme. -/
theorem pullbackDivisors_apply_of_not_closed (d : closedPoints X →₀ ℤ) (y : closedPoints Y)
    (hy : ¬ IsClosed ({a y.val} : Set X)) : pullbackDivisors r s a h d y = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨x, hx⟩
  have he : a y.val = x.val := hx ▸ (liftClosedPoint_over r s a h x)
  exact hy (he.symm ▸ x.property)

/-- Pulling coefficients back to another integral curve commutes with
scalar extension along a commuting square of dominant chart maps. -/
theorem pullbackDivisors_restrict {X' Y' : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    (r' : X' ⟶ Spec (.of K)) [LocallyOfFiniteType r'] (s' : Y' ⟶ Spec (.of E))
    [LocallyOfFiniteType s] (a' : Y' ⟶ X')
    (h' : IsPullback s' a' (Spec.map (CommRingCat.ofHom (algebraMap K E))) r')
    (f : X' ⟶ X) [LocallyOfFiniteType f] [IsDominant f] (g : Y' ⟶ Y) [LocallyOfFiniteType g]
    (w : g ≫ a = a' ≫ f) (hX : topologicalKrullDim X = 1) (hX' : topologicalKrullDim X' ≤ 1)
    (d : closedPoints X →₀ ℤ) (d' : closedPoints X' →₀ ℤ)
    (hd : let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
      ∀ x : closedPoints X', d' x = d ⟨f x.val, f.closePoints_subset_preimage_closedPoints x.property⟩)
    (y : closedPoints Y') :
    let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace s
    pullbackDivisors r' s' a' h' d' y = pullbackDivisors r s a h d
      ⟨g y.val, g.closePoints_subset_preimage_closedPoints y.property⟩ := by
  intro _
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
  let gy : closedPoints Y := ⟨g y.val, g.closePoints_subset_preimage_closedPoints y.property⟩
  have hw : a gy.val = f (a' y.val) := congrArg (fun m : Y' ⟶ X => m y.val) w
  by_cases hy : IsClosed ({a' y.val} : Set X')
  · have hgy : IsClosed ({a gy.val} : Set X) := hw.symm ▸ f.closePoints_subset_preimage_closedPoints hy
    rw [pullbackDivisors_apply_of_closed r' s' a' h' _ y hy,
      pullbackDivisors_apply_of_closed r s a h _ gy hgy, hd]
    exact congrArg d (Subtype.ext hw.symm)
  · have hη : a' y.val = genericPoint X' := by
      by_contra hn
      exact hy (PhilipponCurvePrincipalDivisor.isClosed_singleton_of_ne_genericPoint hX' hn)
    have hη' : a gy.val = genericPoint X :=
      hw.trans ((congrArg (fun q : X' => f q) hη).trans (PhilipponGenericDominance.genericPoint_eq_of_dominant f))
    have hgy : ¬ IsClosed ({a gy.val} : Set X) := fun hc =>
      PhilipponCurvePrincipalDivisor.genericPoint_not_closed_of_dim_one hX (hη' ▸ hc)
    rw [pullbackDivisors_apply_of_not_closed r' s' a' h' _ y hy,
      pullbackDivisors_apply_of_not_closed r s a h _ gy hgy]

private theorem units_map_stalk_to_functionField_surjective {Z : Scheme.{u}} [IsIntegral Z]
    (x : Z) (hx : x = genericPoint Z) :
    Function.Surjective (Units.map (algebraMap (Z.presheaf.stalk x) Z.functionField).toMonoidHom) := by
  change Function.Surjective
    (Units.map (Z.presheaf.stalkSpecializes (genericPoint_specializes x)).hom.toMonoidHom)
  subst x
  rw [show Z.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint Z)) = 𝟙 _ from
    Z.presheaf.stalkSpecializes_refl _]
  exact fun z => ⟨z, Units.ext rfl⟩

include h in
/-- The principal divisor of a rational function after scalar extension is
the pullback of its original principal divisor. -/
theorem pullback_principalDivisor [IsIntegral X] [IsIntegral Y] [IsDominant a]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [NoetherianSpace X] [NoetherianSpace Y]
    (hX : topologicalKrullDim X = 1) (hY : topologicalKrullDim Y = 1)
    (hregX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (hregY : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) (z : Additive X.functionFieldˣ) :
    pullbackDivisors r s a h (principalDivisor X hX.le z) =
      principalDivisor Y hY.le ((Units.map (pullbackFunctionField a).toMonoidHom).toAdditive z) := by
  ext y
  let : IsDiscreteValuationRing (Y.presheaf.stalk y.val) :=
    (coheight_and_dvr_of_closed hY y.val y.property (hregY y.val)).2
  have hcy := (coheight_and_dvr_of_closed hY y.val y.property (hregY y.val)).1
  by_cases hc : IsClosed ({a y.val} : Set X)
  · let x : closedPoints X := ⟨a y.val, hc⟩
    let : IsDiscreteValuationRing (X.presheaf.stalk x.val) :=
      (coheight_and_dvr_of_closed hX x.val hc (hregX _)).2
    have hcx := (coheight_and_dvr_of_closed hX x.val hc (hregX _)).1
    rw [pullbackDivisors_apply_of_closed r s a h _ y hc]
    change principalDivisor X hX.le z x = _
    rw [principalDivisor_apply X hX.le x hcx, principalDivisor_apply Y hY.le y hcy]
    exact (PhilipponDiscreteValuationDivisor.order_map_of_map_maximalIdeal
      (X.presheaf.stalk (a y.val)) X.functionField (a.stalkMap y.val).hom
      (pullbackFunctionField a) (pullbackFunctionField_algebraMap a y.val)
      (map_maximalIdeal r s a h y.val hc) z).symm
  · rw [pullbackDivisors_apply_of_not_closed r s a h _ y hc, principalDivisor_apply Y hY.le y hcy]
    have hg : a y.val = genericPoint X := by
      by_contra hn
      exact hc (PhilipponCurvePrincipalDivisor.isClosed_singleton_of_ne_genericPoint hX.le hn)
    obtain ⟨c, hc⟩ := units_map_stalk_to_functionField_surjective (a y.val) hg z.toMul
    symm
    apply (PhilipponDiscreteValuationDivisor.exact_order _ _ _).mpr
    refine ⟨Additive.ofMul (Units.map (a.stalkMap y.val).hom.toMonoidHom c), Units.ext ?_⟩
    change algebraMap (Y.presheaf.stalk y.val) Y.functionField (a.stalkMap y.val c) =
      pullbackFunctionField a (z.toMul : X.functionField)
    rw [← pullbackFunctionField_algebraMap a y.val]
    exact congrArg (pullbackFunctionField a) (congrArg Units.val hc)

end PhilipponClosedPointScalarExtension
end


end


