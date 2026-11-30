-- Prove2me | Definitions.hex_99.hex_3c.Def_AlgebraicGeometry_TwoAffineGlobalSectionsBaseChange
-- name    : AlgebraicGeometry_TwoAffineGlobalSectionsBaseChange
-- status  : Definition
-- author  : @tomasz
-- created : 2026-11-28T10:45:13.677165+00:00
-- url     : https://prove2.me/theorems/993c728b-8b8b-5063-8ad3-06a83d0f7a6a
-- title:
--   Base change of ordinary global sections on two affine opens
-- statement:
--   The canonical scalar-extension map on global functions is invertible for a two-affine cover with affine intersection.
-- source:
--   Stacks Project, Lemma 59.63.6, https://stacks.math.columbia.edu/tag/0A3P.

import Definitions.hex_69.hex_55.Def_AlgebraicGeometry_OrderedAffineCoverCech
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.Topology.Sheaves.CommRingCat

noncomputable section

section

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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite


namespace PhilipponTwoOpenSectionSequence

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (r : X ⟶ Spec (.of R))

/-- Restriction to two opens as a single linear map to the product. -/
def sectionPair {U V W : X.Opens} (hU : U ≤ W) (hV : V ≤ W) :
    (OModulePresheaf.unit r).obj W →ₗ[R]
      (OModulePresheaf.unit r).obj U × (OModulePresheaf.unit r).obj V :=
  ((OModulePresheaf.unit r).res hU).prod ((OModulePresheaf.unit r).res hV)

/-- The two restrictions to the overlap, with opposite signs. -/
def overlapDifference (U V : X.Opens) :
    (OModulePresheaf.unit r).obj U × (OModulePresheaf.unit r).obj V →ₗ[R]
      (OModulePresheaf.unit r).obj (U ⊓ V) :=
  ((OModulePresheaf.unit r).res inf_le_left).comp (LinearMap.fst R _ _) -
    ((OModulePresheaf.unit r).res inf_le_right).comp (LinearMap.snd R _ _)

/-- The sections over the union identify with the kernel of the difference
map on sections over the two opens. -/
theorem restrict_pair_exact (U V : X.Opens) :
    Function.Injective (sectionPair r (le_sup_left : U ≤ U ⊔ V) le_sup_right) ∧
    Function.Exact (sectionPair r (le_sup_left : U ≤ U ⊔ V) le_sup_right)
      (overlapDifference r U V) := by
  let F := OModulePresheaf.unit r
  let e := X.sheaf.objSupIsoProdEqLocus U V
  have he (z : Γ(X, U ⊔ V)) : (e.hom z).val = sectionPair r le_sup_left le_sup_right z :=
    Prod.ext (X.sheaf.objSupIsoProdEqLocus_hom_fst U V z) (X.sheaf.objSupIsoProdEqLocus_hom_snd U V z)
  refine ⟨?_, ?_⟩
  · intro z w hzw
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    apply Subtype.ext
    exact (he z).trans (hzw.trans (he w).symm)
  · intro x
    change F.res inf_le_left x.1 - F.res inf_le_right x.2 = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro hx
      refine ⟨e.inv ⟨x, hx⟩, ?_⟩
      apply Prod.ext
      · exact X.sheaf.objSupIsoProdEqLocus_inv_fst U V _
      · exact X.sheaf.objSupIsoProdEqLocus_inv_snd U V _
    · rintro ⟨z, rfl⟩
      change F.res inf_le_left (F.res le_sup_left z) = F.res inf_le_right (F.res le_sup_right z)
      rw [F.res_res, F.res_res]

/-- Global sections are the kernel of the difference map on a two-open cover. -/
theorem restrict_pair_exact_top (U V : X.Opens) (h : U ⊔ V = ⊤) :
    Function.Injective (sectionPair r (le_top : U ≤ ⊤) (le_top : V ≤ ⊤)) ∧
    Function.Exact (sectionPair r (le_top : U ≤ ⊤) (le_top : V ≤ ⊤)) (overlapDifference r U V) := by
  let F := OModulePresheaf.unit r
  let f := sectionPair r (le_top : U ≤ ⊤) (le_top : V ≤ ⊤)
  let g := sectionPair r (le_sup_left : U ≤ U ⊔ V) (le_sup_right : V ≤ U ⊔ V)
  let i := F.res h.le
  let j := F.res h.ge
  have hi : Function.LeftInverse j i := by
    intro x
    change F.res h.ge (F.res h.le x) = x
    rw [F.res_res, F.res_refl_apply]
  have hj : Function.LeftInverse i j := by
    intro x
    change F.res h.le (F.res h.ge x) = x
    rw [F.res_res, F.res_refl_apply]
  have hf (x : F.obj ⊤) : f x = g (i x) := by
    apply Prod.ext
    · change F.res (le_top : U ≤ ⊤) x = F.res le_sup_left (F.res h.le x)
      rw [F.res_res]
    · change F.res (le_top : V ≤ ⊤) x = F.res le_sup_right (F.res h.le x)
      rw [F.res_res]
  obtain ⟨hginj, hgexact⟩ := restrict_pair_exact r U V
  refine ⟨fun x y hxy => hi.injective (hginj ((hf x).symm.trans (hxy.trans (hf y)))), ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (hgexact y).mp hy
    exact ⟨j x, by rw [hf, hj, hx]⟩
  · rintro ⟨x, hx⟩
    exact (hgexact y).mpr ⟨i x, (hf x).symm.trans hx⟩

end PhilipponTwoOpenSectionSequence

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PhilipponAffineSectionBaseChange
open PhilipponTwoOpenSectionSequence

namespace PhilipponTwoOpenSectionBaseChange

universe u

/-- Global sections commute with scalar extension for a field scheme
covered by two affine opens with affine overlap. -/
theorem isBaseChange_globalSections {K E : Type u} [Field K] [Field E] [Algebra K E]
    {X Y : Scheme.{u}} (r : X ⟶ Spec (.of K)) (s : Y ⟶ Spec (.of E)) (a : Y ⟶ X)
    (h : IsPullback s a (Spec.map (CommRingCat.ofHom (algebraMap K E))) r)
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (U ⊓ V)) (hcover : U ⊔ V = ⊤) :
    letI := openAlgebra r ⊤
    letI := openAlgebra s (a ⁻¹ᵁ ⊤)
    letI := restrictedModule (R := K) s (a ⁻¹ᵁ ⊤)
    letI := restrictedModule_isScalarTower (R := K) s (a ⁻¹ᵁ ⊤)
    IsBaseChange E (openSectionsLinear r s a h.w.symm ⊤) := by
  let U' := a ⁻¹ᵁ U
  let V' := a ⁻¹ᵁ V
  let W := U ⊓ V
  let W' := U' ⊓ V'
  let := openAlgebra r ⊤
  let := openAlgebra r U
  let := openAlgebra r V
  let := openAlgebra r W
  let := openAlgebra s (a ⁻¹ᵁ ⊤)
  let := openAlgebra s U'
  let := openAlgebra s V'
  let := openAlgebra s (a ⁻¹ᵁ W)
  let := restrictedModule (R := K) s (a ⁻¹ᵁ ⊤)
  let := restrictedModule (R := K) s U'
  let := restrictedModule (R := K) s V'
  let := restrictedModule (R := K) s (a ⁻¹ᵁ W)
  let := restrictedModule_isScalarTower (R := K) s (a ⁻¹ᵁ ⊤)
  let := restrictedModule_isScalarTower (R := K) s U'
  let := restrictedModule_isScalarTower (R := K) s V'
  let := restrictedModule_isScalarTower (R := K) s (a ⁻¹ᵁ W)
  let h₁ := openSectionsLinear r s a h.w.symm ⊤
  let u := openSectionsLinear r s a h.w.symm U
  let v := openSectionsLinear r s a h.w.symm V
  let h₂ := u.prodMap v
  let h₃ := openSectionsLinear r s a h.w.symm W
  let f := sectionPair r (le_top : U ≤ ⊤) (le_top : V ≤ ⊤)
  let g := overlapDifference r U V
  let f' := sectionPair s (le_top : U' ≤ ⊤) (le_top : V' ≤ ⊤)
  let g' := overlapDifference s U' V'
  have hcover' : U' ⊔ V' = ⊤ := by
    change a ⁻¹ᵁ U ⊔ a ⁻¹ᵁ V = ⊤
    rw [← Scheme.Hom.preimage_sup, hcover, Scheme.Hom.preimage_top]
  obtain ⟨hfinj, hex⟩ := restrict_pair_exact_top r U V hcover
  obtain ⟨hfinj', hex'⟩ := restrict_pair_exact_top s U' V' hcover'
  refine IsBaseChange.of_left_exact E h₁ h₂ h₃ (f := f) (g := g) (f' := f') (g' := g')
    ?_ ?_ ?_ (isBaseChange_openSectionsLinear r s a h W hW) hex hfinj hex' hfinj'
  · apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact openSectionsLinear_res r s a h.w.symm (le_top : U ≤ ⊤) x
    · exact openSectionsLinear_res r s a h.w.symm (le_top : V ≤ ⊤) x
  · apply LinearMap.ext
    intro x
    have e₁ := openSectionsLinear_res r s a h.w.symm (inf_le_left : W ≤ U) x.1
    have e₂ := openSectionsLinear_res r s a h.w.symm (inf_le_right : W ≤ V) x.2
    exact ((map_sub h₃ _ _).trans (congrArg₂ Sub.sub e₁ e₂))
  · exact IsBaseChange.prodMap u v (isBaseChange_openSectionsLinear r s a h U hU)
      (isBaseChange_openSectionsLinear r s a h V hV)

end PhilipponTwoOpenSectionBaseChange

end

end


