-- Prove2me | Definitions.hex_58.hex_f3.Def_AlgebraicGeometry_EtaleDivisorSequence
-- name    : AlgebraicGeometry_EtaleDivisorSequence
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-02T23:25:11.874155+00:00
-- url     : https://prove2.me/theorems/58f3ae6d-58b5-58dd-b3c4-e52f9dff6dd4
-- title:
--   The exact sequence of étale divisor sheaves
-- statement:
--   For a smooth integral curve, the étale units, the generic units, and the divisor sheaf form a short exact sequence, with the valuation formula on affine charts.
-- source:
--   Stacks Project, Theorem 59.68.1 and Section 33.44, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_bb.hex_ea.Def_AlgebraicGeometry_EtaleDivisorChartNaturality
import Definitions.hex_8a.hex_e5.Def_AlgebraicGeometry_EtaleDivisorClassesDegree
import Definitions.hex_7a.hex_83.Def_AlgebraicGeometry_EtaleFieldUnitsGalois
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology
import Definitions.hex_21.hex_7e.Def_P2M_Util
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Theorems.hex_b6.hex_eb.Thm_AlgebraicGeometry_Scheme_exists_etale_H_zero_preimage_of_filtered_coefficients
import Theorems.hex_2f.hex_95.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_ringKrullDim_stalk_eq_of_isClosed
import Theorems.hex_de.hex_78.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_le
import Theorems.hex_cb.hex_52.Thm_AlgebraicGeometry_Smooth_exists_smoothOfRelativeDimension_of_preconnectedSpace
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk

noncomputable section

section

set_option synthInstance.maxHeartbeats 240000

set_option maxHeartbeats 750000

set_option linter.style.haveILetI false

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace PhilipponDominatingIntegralOpen

/-- A dense continuous image of a noetherian space into an irreducible space
already has a dense image on an irreducible open of the source. -/
lemma exists_irreducible_open_dense_image
    {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    [NoetherianSpace Y] [IrreducibleSpace X]
    (f : Y → X) (hf : Continuous f) (hd : DenseRange f) :
    ∃ U : Set Y, IsOpen U ∧ IsIrreducible U ∧ Dense (f '' U) := by
  classical
  let C := irreducibleComponents Y
  have hC : C.Finite := NoetherianSpace.finite_irreducibleComponents
  let T := (fun Z : Set Y => closure (f '' Z)) '' C
  have hT : T.Finite := hC.image _
  have hclosed : ∀ A ∈ T, IsClosed A := by
    rintro A ⟨Z, _, rfl⟩
    exact isClosed_closure
  have hcover : (Set.univ : Set X) ⊆ ⋃₀ T := by
    have hsub : Set.range f ⊆ ⋃₀ T := by
      rintro x ⟨y, rfl⟩
      apply Set.mem_sUnion.mpr
      refine ⟨closure (f '' irreducibleComponent y), ?_, ?_⟩
      · exact ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y, rfl⟩
      · exact subset_closure ⟨y, mem_irreducibleComponent, rfl⟩
    rw [← hd.closure_range]
    exact closure_minimal hsub (by
      rw [Set.sUnion_eq_biUnion]
      exact hT.isClosed_biUnion hclosed)
  obtain ⟨A, hAT, hA⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X : IsIrreducible (Set.univ : Set X)) hT.toFinset
    (by simpa using hclosed) (by simpa using hcover)
  have hAT' : A ∈ T := by simpa using hAT
  obtain ⟨Z, hZ, rfl⟩ := hAT'
  have hZd : closure (f '' Z) = Set.univ := Set.eq_univ_of_univ_subset hA
  let U := (⋃₀ (C \ {Z}))ᶜ
  have hU : IsOpen U := by
    dsimp only [U]
    rw [isOpen_compl_iff, Set.sUnion_eq_biUnion]
    exact hC.sdiff.isClosed_biUnion (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)
  have hUZ : closure U = Z := closure_sUnion_irreducibleComponents_sdiff_singleton hC Z hZ
  refine ⟨U, hU, ?_, ?_⟩
  · exact isIrreducible_iff_closure.mp (hUZ.symm ▸ hZ.1)
  · rw [dense_iff_closure_eq, ← closure_image_closure hf, hUZ, hZd]

lemma exists_integral_open_dominant
    {Y X : Scheme.{u}} [IsReduced Y] [NoetherianSpace Y] [IsIntegral X]
    (f : Y ⟶ X) [IsDominant f] :
    ∃ U : Y.Opens, IsIntegral U ∧ IsDominant (U.ι ≫ f) := by
  obtain ⟨U, hU, hiU, hdU⟩ := exists_irreducible_open_dense_image f f.continuous f.denseRange
  let V : Y.Opens := ⟨U, hU⟩
  haveI : IrreducibleSpace V := Subtype.irreducibleSpace hiU
  have hV : IsIntegral V := isIntegral_of_irreducibleSpace_of_isReduced _
  refine ⟨V, hV, ⟨?_⟩⟩
  have heq : Set.range (V.ι ≫ f) = f '' U := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  change Dense (Set.range (V.ι ≫ f))
  rw [heq]
  exact hdU

end PhilipponDominatingIntegralOpen
end

end


section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace PhilipponNormalComponents

/-- A domain stalk forces all components through the point to be the
closure of the same irreducible local spectrum. -/
lemma component_eq_closure_stalk_range
    {X : Scheme.{u}} (x : X) [IsDomain (X.presheaf.stalk x)]
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) (hx : x ∈ Z) :
    Z = closure (Set.range (X.fromSpecStalk x)) := by
  have hR : IsIrreducible (closure (Set.range (X.fromSpecStalk x))) := by
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ (Spec (X.presheaf.stalk x))).image
        (X.fromSpecStalk x) (X.fromSpecStalk x).continuous.continuousOn).closure
  have hg := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hm : hZ.1.genericPoint ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact hg.specializes hx
  have hsub : Z ⊆ closure (Set.range (X.fromSpecStalk x)) := by
    rw [← hg.def]
    exact closure_mono (Set.singleton_subset_iff.mpr hm)
  exact hsub.antisymm (hZ.2 hR hsub)

lemma component_eq_of_mem
    {X : Scheme.{u}} (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    {Z W : Set X} (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X)
    (x : X) (hxZ : x ∈ Z) (hxW : x ∈ W) : Z = W := by
  haveI := hX x
  exact (component_eq_closure_stalk_range x hZ hxZ).trans
    (component_eq_closure_stalk_range x hW hxW).symm

lemma isClopen_component
    {X : Scheme.{u}} [NoetherianSpace X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X) : IsClopen Z := by
  classical
  have heq : Z = (⋃₀ (irreducibleComponents X \ {Z}))ᶜ := by
    ext x
    constructor
    · intro hx hother
      obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hother
      have he := component_eq_of_mem hX hZ hW.1 x hx hxW
      exact hW.2 (Set.mem_singleton_iff.mpr he.symm)
    · intro hx
      obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp
        (show x ∈ ⋃₀ irreducibleComponents X by rw [sUnion_irreducibleComponents]; trivial)
      have he : W = Z := by
        by_contra hn
        exact hx (Set.mem_sUnion.mpr ⟨W, ⟨hW, by simpa using hn⟩, hxW⟩)
      simpa only [he] using hxW
  refine ⟨isClosed_of_mem_irreducibleComponents Z hZ, ?_⟩
  rw [heq, isOpen_compl_iff, Set.sUnion_eq_biUnion]
  exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
    (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)

/-- Selecting an integral component of a locally domain noetherian scheme
preserves properness of maps out of it, because its inclusion is also closed. -/
lemma exists_integral_clopen_dominant
    {Y X : Scheme.{u}} [NoetherianSpace Y] [IsIntegral X]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (f : Y ⟶ X) [IsDominant f] :
    ∃ U : Y.Opens, IsIntegral U ∧ IsClosedImmersion U.ι ∧ IsDominant (U.ι ≫ f) := by
  haveI (y : Y) : IsDomain (Y.presheaf.stalk y) := hY y
  haveI : IsReduced Y := isReduced_of_isReduced_stalk Y
  obtain ⟨V, _hV, hiV, hdV⟩ :=
    PhilipponDominatingIntegralOpen.exists_irreducible_open_dense_image f f.continuous f.denseRange
  obtain ⟨Z, hZ, hVZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible V hiV
  have hcZ := isClopen_component hY hZ
  let U : Y.Opens := ⟨Z, hcZ.2⟩
  haveI : IrreducibleSpace U := Subtype.irreducibleSpace hZ.1
  have hiU : IsIntegral U := isIntegral_of_irreducibleSpace_of_isReduced _
  have hcU : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion U.ι (by
    rw [Scheme.Opens.range_ι]
    change IsClosed Z
    exact hcZ.1)
  refine ⟨U, hiU, hcU, ⟨?_⟩⟩
  have heq : Set.range (U.ι ≫ f) = f '' Z := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  change Dense (Set.range (U.ι ≫ f))
  rw [heq]
  exact hdV.mono (Set.image_mono hVZ)

end PhilipponNormalComponents
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace PhilipponIntegralAffineEtaleSite

universe u

/-- The integral affine objects of the small étale site. -/
def integralAffine (X : Scheme.{u}) : ObjectProperty X.Etale :=
  fun U => IsIntegral U.left ∧ IsAffine U.left

/-- A locally Noetherian scheme with domain stalks has open neighborhoods
which are integral and affine. -/
theorem exists_integral_affine_neighborhood {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (y : Y) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ Y),
      IsIntegral Z ∧ IsAffine Z ∧ IsOpenImmersion f ∧ y ∈ Set.range f := by
  obtain ⟨A, hA, hy, _⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := ⊤) trivial
  let : IsAffine A.toScheme := hA
  let : IsLocallyNoetherian A.toScheme := LocallyOfFiniteType.isLocallyNoetherian A.ι
  let : IsNoetherian A.toScheme := ⟨⟩
  let a : A.toScheme := ⟨y, hy⟩
  have hdom (z : A.toScheme) : IsDomain (A.toScheme.presheaf.stalk z) := by
    let : IsDomain (Y.presheaf.stalk z.val) := hY z.val
    exact Function.Injective.isDomain (A.stalkIso z).hom.hom (A.stalkIso z).commRingCatIsoToRingEquiv.injective
  let (z : A.toScheme) : IsDomain (A.toScheme.presheaf.stalk z) := hdom z
  let : IsReduced A.toScheme := isReduced_of_isReduced_stalk A.toScheme
  obtain ⟨C, hC, ha⟩ := Set.mem_sUnion.mp
    (show a ∈ ⋃₀ irreducibleComponents A.toScheme by rw [sUnion_irreducibleComponents]; trivial)
  have hc := PhilipponNormalComponents.isClopen_component hdom hC
  let W : A.toScheme.Opens := ⟨C, hc.2⟩
  let : IrreducibleSpace W := Subtype.irreducibleSpace hC.1
  let : IsIntegral W.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion W.ι (by
    rw [Scheme.Opens.range_ι]
    exact hc.1)
  refine ⟨W.toScheme, W.ι ≫ A.ι, inferInstance, isAffine_of_isAffineHom W.ι, inferInstance, ?_⟩
  exact ⟨⟨a, ha⟩, rfl⟩

/-- If all étale charts have domain stalks, the integral affine objects
form a covering basis for the small étale site. -/
theorem isCoverDense_integralAffine (X : Scheme.{u}) [IsLocallyNoetherian X]
    (h : ∀ U : X.Etale, ∀ x : U.left, IsDomain (U.left.presheaf.stalk x)) :
    (integralAffine X).ι.IsCoverDense X.smallEtaleTopology := by
  constructor
  intro U
  let f : U.left ⟶ X := U.hom
  let : Etale f := inferInstanceAs (Etale U.hom)
  let : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian f
  classical
  choose Z p hZ hA hI hc using exists_integral_affine_neighborhood (h U)
  let (x : U.left) : IsOpenImmersion (p x) := hI x
  let B (x : U.left) : (integralAffine X).FullSubcategory :=
    ⟨Scheme.Etale.mk (p x ≫ f), ⟨hZ x, hA x⟩⟩
  let v (x : U.left) : ((integralAffine X).ι.obj (B x)) ⟶ U :=
    MorphismProperty.Over.homMk (p x) rfl trivial
  have hv : Sieve.ofArrows (fun x => (integralAffine X).ι.obj (B x)) v ∈ X.smallEtaleTopology U := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff v).mpr
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, hc x⟩
  apply X.smallEtaleTopology.superset_covering _ hv
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨x⟩
  exact Presieve.in_coverByImage (integralAffine X).ι (v x)

end PhilipponIntegralAffineEtaleSite
end


section
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 30000
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

namespace PhilipponIntegralDimension

lemma ring_dimension_le_of_integral {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) : ringKrullDim S ≤ ringKrullDim R := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro I J h
  exact Ideal.IsIntegral.comap_lt_comap (R := R) h

lemma dimension_eq_iSup_stalk (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, ringKrullDim (X.presheaf.stalk x) := by
  rw [show topologicalKrullDim X = Order.krullDim X from
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  simp_rw [Order.krullDim_eq_iSup_coheight, ringKrullDim_stalk_eq_coheight]

lemma stalk_dimension_le {X : Scheme.{u}} (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  rw [dimension_eq_iSup_stalk]
  exact le_iSup (fun x : X => ringKrullDim (X.presheaf.stalk x)) x

lemma affine_dimension_eq (X : Scheme.{u}) [IsAffine X] :
    topologicalKrullDim X = ringKrullDim Γ(X, ⊤) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsHomeomorph.topologicalKrullDim_eq X.isoSpec.hom X.isoSpec.hom.homeomorph.isHomeomorph

/-- An integral morphism cannot increase Krull dimension, without a finite-type hypothesis. -/
theorem dimension_le_of_integral {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [dimension_eq_iSup_stalk]
  refine iSup_le fun x => ?_
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  let W := f ⁻¹ᵁ V
  have hW : IsAffineOpen W := hV.preimage f
  letI : IsAffine (W : Scheme) := hW
  letI : IsAffine (V : Scheme) := hV
  let z : W := ⟨x, hx⟩
  have he : ringKrullDim (X.presheaf.stalk x) =
      ringKrullDim ((W : Scheme).presheaf.stalk z) :=
    ringKrullDim_eq_of_ringEquiv
      (asIso (W.ι.stalkMap z)).commRingCatIsoToRingEquiv
  have hsec : ringKrullDim Γ(X, W) ≤ ringKrullDim Γ(Y, V) :=
    ring_dimension_le_of_integral (f.app V).hom (f.isIntegral_app V hV)
  have hdimW : topologicalKrullDim (W : Scheme) = ringKrullDim Γ(X, W) := by
    rw [affine_dimension_eq]
    exact ringKrullDim_eq_of_ringEquiv W.topIso.commRingCatIsoToRingEquiv
  have hdimV : topologicalKrullDim (V : Scheme) = ringKrullDim Γ(Y, V) := by
    rw [affine_dimension_eq]
    exact ringKrullDim_eq_of_ringEquiv V.topIso.commRingCatIsoToRingEquiv
  calc
    ringKrullDim (X.presheaf.stalk x) =
        ringKrullDim ((W : Scheme).presheaf.stalk z) := he
    _ ≤ topologicalKrullDim (W : Scheme) := stalk_dimension_le (X := (W : Scheme)) z
    _ = ringKrullDim Γ(X, W) := hdimW
    _ ≤ ringKrullDim Γ(Y, V) := hsec
    _ = topologicalKrullDim (V : Scheme) := hdimV.symm
    _ ≤ topologicalKrullDim Y := topologicalKrullDim_subspace_le Y (V : Set Y)

/-- Base change by an arbitrary algebraic field extension does not increase dimension. -/
theorem dimension_le_algebraic_baseChange
    (K L : Type u) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of K)) :
    topologicalKrullDim (pullback π (Spec.map (CommRingCat.ofHom (algebraMap K L))) : Scheme.{u}) ≤
      topologicalKrullDim X := by
  haveI : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  exact dimension_le_of_integral (pullback.fst π (Spec.map (CommRingCat.ofHom (algebraMap K L))))

lemma dimension_le_of_openCover {X : Scheme.{u}} (U : X.OpenCover) (d : WithBot ℕ∞)
    (h : ∀ i, topologicalKrullDim (U.X i) ≤ d) : topologicalKrullDim X ≤ d := by
  rw [dimension_eq_iSup_stalk]
  refine iSup_le fun x => ?_
  obtain ⟨i, y, rfl⟩ := U.exists_eq x
  have he : ringKrullDim (X.presheaf.stalk (U.f i y)) =
      ringKrullDim ((U.X i).presheaf.stalk y) :=
    ringKrullDim_eq_of_ringEquiv (asIso ((U.f i).stalkMap y)).commRingCatIsoToRingEquiv
  exact (he.trans_le (stalk_dimension_le (X := U.X i) y)).trans (h i)

end PhilipponIntegralDimension
end


section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace PhilipponSmoothRelativeDimension

lemma dimension_eq_of_smoothOfRelativeDimension
    (K : Type u) [Field K] {X : Scheme.{u}} [Nonempty X]
    (f : X ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension d f] :
    topologicalKrullDim X = (d : WithBot ℕ∞) := by
  letI : Smooth f := SmoothOfRelativeDimension.smooth d f
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, _hx, hclosed⟩ := nonempty_inter_closedPoints
    (X := X) Set.univ_nonempty isOpen_univ.isLocallyClosed
  apply le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le f d)
  calc
    (d : WithBot ℕ∞) = ringKrullDim (X.presheaf.stalk x) :=
      (SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed K f d x hclosed).symm
    _ ≤ topologicalKrullDim X := PhilipponIntegralDimension.stalk_dimension_le x

/-- On a preconnected smooth source, the dimension of any one nonempty
actual fibre determines the relative dimension of the whole morphism. -/
theorem smoothOfRelativeDimension_of_fiber_dimension
    {X Y : Scheme.{u}} [PreconnectedSpace X] (f : X ⟶ Y) [Smooth f]
    (y : Y) [Nonempty (f.fiber y)] (d : ℕ)
    (hdim : topologicalKrullDim (f.fiber y) = (d : WithBot ℕ∞)) :
    SmoothOfRelativeDimension d f := by
  obtain ⟨n, hn⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace f
  letI : SmoothOfRelativeDimension n f := hn
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  letI : SmoothOfRelativeDimension n (f.fiberToSpecResidueField y) :=
    MorphismProperty.pullback_snd f (Y.fromSpecResidueField y) inferInstance
  have hF := dimension_eq_of_smoothOfRelativeDimension
    (Y.residueField y) (f.fiberToSpecResidueField y) n
  have he : (n : WithBot ℕ∞) = (d : WithBot ℕ∞) := hF.symm.trans hdim
  have hnd : n = d := by exact_mod_cast he
  cases hnd
  exact hn

end PhilipponSmoothRelativeDimension
end

end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_isRegularLocalRing_localization_atPrime_of_etale_of_comap

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 800000

noncomputable section

open IsLocalRing Localization

namespace ChildB

private theorem isNoetherianRing_of_essFiniteType (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [Algebra.EssFiniteType R S] :
    IsNoetherianRing S := by
  haveI hN : IsNoetherianRing (Algebra.EssFiniteType.subalgebra R S) :=
    Algebra.FiniteType.isNoetherianRing R _
  exact IsLocalization.isNoetherianRing (Algebra.EssFiniteType.submonoid R S) S hN

end ChildB

theorem etaleRegularAt
    (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (q : Ideal B) [q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap A B)))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  haveI := hreg
  haveI hlo : q.LiesOver (q.comap (algebraMap A B)) := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver (q.comap (algebraMap A B)) q

  haveI : Algebra.FormallyUnramified A B := inferInstance
  haveI hIU : Algebra.IsUnramifiedAt A q := by
    unfold Algebra.IsUnramifiedAt
    infer_instance
  haveI hEFTa : Algebra.EssFiniteType A (Localization.AtPrime q) := inferInstance
  haveI hEFT : Algebra.EssFiniteType (Localization.AtPrime (q.comap (algebraMap A B)))
      (Localization.AtPrime q) := Algebra.EssFiniteType.of_comp A _ _
  haveI hNoeth : IsNoetherianRing (Localization.AtPrime q) :=
    ChildB.isNoetherianRing_of_essFiniteType (Localization.AtPrime (q.comap (algebraMap A B))) _

  have hmap : (maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B)))).map
      (algebraMap _ (Localization.AtPrime q)) = maximalIdeal (Localization.AtPrime q) :=
    Algebra.FormallyUnramified.map_maximalIdeal

  have h1 : (maximalIdeal (Localization.AtPrime q)).spanFinrank ≤
      (maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B)))).spanFinrank := by
    rw [← hmap]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)

  haveI : Module.Flat A B := inferInstance
  haveI hflat : Module.Flat (Localization.AtPrime (q.comap (algebraMap A B)))
      (Localization.AtPrime q) := inferInstance

  haveI hlom2 : (maximalIdeal (Localization.AtPrime q)).LiesOver
      (maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B)))) := by
    constructor
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    exact not_iff_not.mpr
      ⟨fun h => IsLocalHom.map_nonunit x h, fun h => h.map (algebraMap _ _)⟩ |>.symm

  have h2 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (R := Localization.AtPrime (q.comap (algebraMap A B))) (S := Localization.AtPrime q)
    (maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B))))
    (maximalIdeal (Localization.AtPrime q))

  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  calc ((maximalIdeal (Localization.AtPrime q)).spanFinrank : WithBot ℕ∞)
      ≤ ((maximalIdeal (Localization.AtPrime
          (q.comap (algebraMap A B)))).spanFinrank : WithBot ℕ∞) := by exact_mod_cast h1
    _ = ringKrullDim (Localization.AtPrime (q.comap (algebraMap A B))) :=
        hreg.spanFinrank_maximalIdeal
    _ = ((maximalIdeal (Localization.AtPrime
          (q.comap (algebraMap A B)))).height : WithBot ℕ∞) :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm
    _ ≤ ((maximalIdeal (Localization.AtPrime q)).height : WithBot ℕ∞) := by
        rw [h2]
        exact_mod_cast le_self_add
    _ = ringKrullDim (Localization.AtPrime q) :=
        IsLocalRing.maximalIdeal_height_eq_ringKrullDim

end

end S_isRegularLocalRing_localization_atPrime_of_etale_of_comap
end P2MW
export P2MW.S_isRegularLocalRing_localization_atPrime_of_etale_of_comap (etaleRegularAt)
end


section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace PhilipponMultiplicity.AlgebraicGroupCM

/-- Standard smooth presentations are étale over a polynomial algebra, whose
prime localizations are regular. -/
theorem regularAt_of_standardSmooth (K R : Type*) [Field K] [CommRing R] [Algebra K R]
    [Algebra.IsStandardSmooth K R] (q : Ideal R) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  obtain ⟨n, f, hf, he⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (f := algebraMap K R) (RingHom.isStandardSmooth_algebraMap.mpr inferInstance)
  algebraize [f]
  haveI : IsRegularRing K := inferInstance
  haveI : IsRegularRing (MvPolynomial (Fin n) K) :=
    MvPolynomial.isRegularRing_of_isRegularRing K
  exact P2MW.S_isRegularLocalRing_localization_atPrime_of_etale_of_comap.etaleRegularAt
    (MvPolynomial (Fin n) K) R q
    (IsRegularRing.isRegularLocalRing_localization _)

/-- Smoothness at a prime suffices: choose a standard smooth neighbourhood
and identify its localization with the original local ring. -/
theorem regularAt_of_smoothAt (K R : Type*) [Field K] [CommRing R] [Algebra K R]
    [Algebra.FinitePresentation K R] (p : Ideal R) [hp : p.IsPrime]
    [Algebra.IsSmoothAt K p] : IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth K p
  letI := hstd
  have hdis : Disjoint (Submonoid.powers f : Set R) (p : Set R) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  let q := p.map (algebraMap R (Localization.Away f))
  haveI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers f) (Localization.Away f) p hp hdis
  have heq : q.comap (algebraMap R (Localization.Away f)) = p :=
    IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers f)
      (Localization.Away f) hp hdis
  letI : IsRegularLocalRing (Localization.AtPrime q) :=
    regularAt_of_standardSmooth K (Localization.Away f) q
  haveI : IsLocalization p.primeCompl (Localization.AtPrime q) := by
    have heq' : (q.comap (algebraMap R (Localization.Away f))).primeCompl = p.primeCompl := by
      ext x
      change x ∉ q.comap (algebraMap R (Localization.Away f)) ↔ x ∉ p
      rw [heq]
    rw [← heq']
    infer_instance
  exact IsRegularLocalRing.of_ringEquiv
    ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (Localization.AtPrime q)).symm.toRingEquiv)

end PhilipponMultiplicity.AlgebraicGroupCM
end

end


section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

/-- Smooth schemes over any field have regular local rings. This uses
the previously checked standard-smooth/etale local calculation and
does not assume perfectness of the ground field. -/
theorem PhilipponSmoothSchemeRegular.stalk
    (K : Type u) [Field K] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of K)) [Smooth π] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  let R := Γ(X, U)
  let φ : K →+* R :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appLE ⊤ U (by simp)).hom
  letI : Algebra K R := φ.toAlgebra
  have hφ : φ.Smooth := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv))
    (π.smooth_appLE (isAffineOpen_top _) hU (by simp))
  letI : Algebra.Smooth K R := hφ
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  haveI : p.IsPrime := inferInstance
  letI : IsRegularLocalRing (Localization.AtPrime p) :=
    PhilipponMultiplicity.AlgebraicGroupCM.regularAt_of_smoothAt K R p
  letI : Algebra R (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) p := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (X.presheaf.stalk x)).toRingEquiv
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PhilipponEtaleCurveDivisorReduction (divisorSheaf)
open PhilipponEtaleDivisorChartExactness (divisorAt genericUnits)
open PhilipponEtaleDivisorSections (divisorSectionsEquiv divisorSectionsEquiv_restrict_closedPoint)
open PhilipponEtaleTwoAffineFilteredSections (AffineLifting)
open PhilipponIntegralAffineEtaleSite (integralAffine)
open PhilipponKummerBaseChange (unitsToPushforward)

namespace PhilipponEtaleDivisorSequence

universe u

/-- Integral affine charts cover the small étale site of a smooth scheme over a field. -/
theorem integralAffine_isCoverDense_of_smooth (K : Type u) [Field K] {X : Scheme.{u}}
    (r : X ⟶ Spec (.of K)) [Smooth r] :
    (integralAffine X).ι.IsCoverDense X.smallEtaleTopology := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian r
  apply PhilipponIntegralAffineEtaleSite.isCoverDense_integralAffine X
  intro U x
  let f : U.left ⟶ X := U.hom
  let : Etale f := inferInstanceAs (Etale U.hom)
  let : Field Γ(Spec (.of K), ⊤) := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  exact (Smooth.isDomain_and_isIntegrallyClosed_stalk (f ≫ r) x).1

/-- The map on each integral affine chart is the tuple of local valuations. -/
def HasDivisorChartValues (hLift : AffineLifting.{u}) (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] [QuasiSeparatedSpace X]
    (r : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 r]
    (v : genericUnits X ⟶ divisorSheaf X) : Prop :=
  ∀ (U : (integralAffine X).FullSubcategory) (hU : topologicalKrullDim U.obj.left ≤ 1),
    let f : U.obj.left ⟶ X := U.obj.hom
    let : Etale f := inferInstanceAs (Etale U.obj.hom)
    let : Smooth r := SmoothOfRelativeDimension.smooth 1 r
    let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
    let : IsIntegral U.obj.left := U.property.1
    let : IsAffine U.obj.left := U.property.2
    let : IsLocallyNoetherian U.obj.left := LocallyOfFiniteType.isLocallyNoetherian (f ≫ r)
    let : IsNoetherian U.obj.left := ⟨⟩
    let : QuasiCompact f := inferInstance
    let : LocallyQuasiFinite f :=
      PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale f
    let : IsDominant f := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace f f.isOpenMap⟩
    v.hom.app (op U.obj) = divisorAt hLift f hU

/-- On a smooth integral curve, the divisor map extends from integral affine
charts to the étale site with its original valuation formula on each chart. -/
theorem exists_divisorMap_exact_on_integral_affine_with_values (hLift : AffineLifting.{u})
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X] [QuasiSeparatedSpace X]
    (r : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 r] :
    let i := unitsToPushforward (X.fromSpecResidueField (genericPoint X))
    ∃ v : genericUnits X ⟶ divisorSheaf X,
      HasDivisorChartValues hLift K r v ∧
      ∀ U : (integralAffine X).FullSubcategory,
      Function.Injective (i.hom.app (op U.obj)) ∧
        Function.Exact (i.hom.app (op U.obj)) (v.hom.app (op U.obj)) ∧
        ∀ s : (divisorSheaf X).obj.obj (op U.obj), Presheaf.imageSieve v.hom s ∈ X.smallEtaleTopology U.obj := by
  let : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace r
  let B := (integralAffine X).FullSubcategory
  let G := (integralAffine X).ι
  let : G.IsCoverDense X.smallEtaleTopology :=
    integralAffine_isCoverDense_of_smooth K r
  let f (U : B) : U.obj.left ⟶ X := U.obj.hom
  let (U : B) : Etale (f U) := inferInstanceAs (Etale U.obj.hom)
  let (U : B) : IsIntegral U.obj.left := U.property.1
  let (U : B) : IsAffine U.obj.left := U.property.2
  let (U : B) : IsLocallyNoetherian U.obj.left := LocallyOfFiniteType.isLocallyNoetherian (f U ≫ r)
  let (U : B) : IsNoetherian U.obj.left := ⟨⟩
  let (U : B) : QuasiCompact (f U) := inferInstance
  let (U : B) : LocallyQuasiFinite (f U) :=
    PhilipponEtaleCoverRefinement.locallyQuasiFinite_of_quasiCompact_etale (f U)
  let (U : B) : IsDominant (f U) := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace (f U) (f U).isOpenMap⟩
  have hdim (U : B) : topologicalKrullDim U.obj.left = 1 := by
    let : SmoothOfRelativeDimension 1 (f U ≫ r) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (f U ≫ r))
    exact PhilipponSmoothRelativeDimension.dimension_eq_of_smoothOfRelativeDimension K (f U ≫ r) 1
  have hreg (U : B) (x : U.obj.left) : IsRegularLocalRing (U.obj.left.presheaf.stalk x) :=
    PhilipponSmoothSchemeRegular.stalk K (f U ≫ r) x
  let P := genericUnits X
  let D := divisorSheaf X
  let d (U : B) : P.obj.obj (op U.obj) ⟶ D.obj.obj (op U.obj) := divisorAt hLift (f U) (hdim U).le
  let t : G.op ⋙ P.obj ⟶ G.op ⋙ D.obj := by
    refine { app := fun U => d U.unop, naturality := ?_ }
    intro U V g
    let g' : V.unop.obj ⟶ U.unop.obj := g.unop.hom
    exact PhilipponEtaleDivisorChartExactness.divisorAt_naturality hLift g'
      (hdim V.unop) (hdim U.unop) (hreg V.unop) (hreg U.unop)
  obtain ⟨v, hv⟩ := (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense
    X.smallEtaleTopology G P.obj D.obj D.property).surjective t
  refine ⟨⟨v⟩, (fun U _ => NatTrans.congr_app hv (op U)), fun U => ?_⟩
  have he : v.app (op U.obj) = d U := NatTrans.congr_app hv (op U)
  obtain ⟨hi, hx, hloc⟩ := PhilipponEtaleDivisorChartExactness.divisorAt_exact_and_locally_surjective
    hLift (f U) (hdim U) (hreg U)
  refine ⟨hi, he.symm ▸ hx, ?_⟩
  intro s
  let : JacobsonSpace U.obj.left := LocallyOfFiniteType.jacobsonSpace (f U)
  have H (y : U.obj.left) : ∃ (W : X.Etale) (g : W ⟶ U.obj),
      y ∈ Set.range g.left ∧ Presheaf.imageSieve v s g := by
    obtain ⟨a, V, hy, ha⟩ := hloc s y
    obtain ⟨A, hA, hyA, hAV⟩ := exists_isAffineOpen_mem_and_subset hy
    let : Nonempty A := ⟨⟨y, hyA⟩⟩
    let Z : B := ⟨Scheme.Etale.mk (A.ι ≫ f U), ⟨inferInstanceAs (IsIntegral A.toScheme), hA⟩⟩
    let g : Z.obj ⟶ U.obj := MorphismProperty.Over.homMk A.ι rfl trivial
    let a' : P.obj.obj (op U.obj) := a
    refine ⟨Z.obj, g, ⟨⟨y, hyA⟩, rfl⟩, ⟨P.obj.map g.op a', ?_⟩⟩
    refine (NatTrans.naturality_apply v g.op a').trans ?_
    rw [he]
    apply (divisorSectionsEquiv hLift (f Z)).injective
    ext x
    let y' : U.obj.left := g.left x.val
    have hy' : IsClosed ({y'} : Set U.obj.left) :=
      A.ι.closePoints_subset_preimage_closedPoints x.property
    have hleft := divisorSectionsEquiv_restrict_closedPoint hLift g (d U a) x hy'
    have hright := divisorSectionsEquiv_restrict_closedPoint hLift g s x hy'
    let x' : A := x.val
    exact hleft.trans ((ha ⟨y', hy'⟩ (hAV x'.property)).trans hright.symm)
  classical
  choose W g hg hvg using H
  have hgcover : Sieve.ofArrows W g ∈ X.smallEtaleTopology U.obj :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr
      (Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨y, hg y⟩)
  apply X.smallEtaleTopology.superset_covering _ hgcover
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨y⟩
  exact hvg y

/-- The divisor map has the regular units as its kernel on integral affine
étale charts and its sections lift locally. -/
theorem exists_divisorMap_exact_on_integral_affine (hLift : AffineLifting.{u})
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X] [QuasiSeparatedSpace X]
    (r : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 r] :
    let i := unitsToPushforward (X.fromSpecResidueField (genericPoint X))
    ∃ v : genericUnits X ⟶ divisorSheaf X, ∀ U : (integralAffine X).FullSubcategory,
      Function.Injective (i.hom.app (op U.obj)) ∧
        Function.Exact (i.hom.app (op U.obj)) (v.hom.app (op U.obj)) ∧
        ∀ s : (divisorSheaf X).obj.obj (op U.obj), Presheaf.imageSieve v.hom s ∈ X.smallEtaleTopology U.obj := by
  obtain ⟨v, _, h⟩ := exists_divisorMap_exact_on_integral_affine_with_values hLift K r
  exact ⟨v, h⟩

private theorem shortExact_of_integralAffine {X : Scheme.{u}}
    (hCover : (integralAffine X).ι.IsCoverDense X.smallEtaleTopology)
    {A P D : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (i : A ⟶ P) (v : P ⟶ D)
    (h : ∀ U : (integralAffine X).FullSubcategory, Function.Injective (i.hom.app (op U.obj)) ∧
      Function.Exact (i.hom.app (op U.obj)) (v.hom.app (op U.obj)) ∧
      ∀ s : D.obj.obj (op U.obj), Presheaf.imageSieve v.hom s ∈ X.smallEtaleTopology U.obj) :
    ∃ hz : i ≫ v = 0, (ShortComplex.mk i v hz).ShortExact := by
  let J := X.smallEtaleTopology
  let G := (integralAffine X).ι
  let B := (integralAffine X).FullSubcategory
  let : G.IsCoverDense J := hCover
  let R := sheafToPresheaf J AddCommGrpCat.{u} ⋙
    ((Functor.whiskeringLeft Bᵒᵖ X.Etaleᵒᵖ AddCommGrpCat.{u}).obj G.op)
  have hmap (M N : Sheaf J AddCommGrpCat.{u}) :
      Function.Bijective (R.map : (M ⟶ N) → (R.obj M ⟶ R.obj N)) :=
    (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense J G M.obj N.obj N.property).comp
      (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{u}).homEquiv.bijective
  let : R.Full := ⟨fun {M N} => (hmap M N).surjective⟩
  let : R.Faithful := ⟨fun {M N} => (hmap M N).injective⟩
  have hz : i ≫ v = 0 := by
    apply R.map_injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro a
    exact (h U.unop).2.1 _ |>.mpr ⟨a, rfl⟩
  let S := ShortComplex.mk i v hz
  let c := KernelFork.ofι i hz
  have hc : IsLimit c := by
    apply isLimitOfReflects R
    apply evaluationJointlyReflectsLimits
    intro U
    let F := R ⋙ (evaluation Bᵒᵖ AddCommGrpCat.{u}).obj U
    let T := S.map F
    have : Mono T.f := (AddCommGrpCat.mono_iff_injective T.f).mpr (h U.unop).1
    have he : T.Exact := (ShortComplex.ab_exact_iff_function_exact T).mpr (h U.unop).2.1
    change IsLimit (F.mapCone c)
    exact (c.isLimitMapConeEquiv F).symm he.fIsKernel
  have hv : Epi v := by
    apply (Sheaf.isLocallySurjective_iff_epi' (J := J) AddCommGrpCat.{u} v).mp
    constructor
    intro U s
    apply J.transitive (G.is_cover_of_isCoverDense J U)
    intro V g ⟨⟨W, a, b, hab⟩⟩
    rw [← hab, Sieve.pullback_comp, Presheaf.pullback_imageSieve]
    exact J.pullback_stable a ((h W).2.2 (D.obj.map b.op s))
  exact ⟨hz, ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hc) (mono_of_isLimit_fork hc) hv⟩

/-- The étale divisor sequence of a smooth integral quasi-separated curve,
with the valuation formula on integral affine charts. -/
theorem exists_divisor_shortExact_with_values (hLift : AffineLifting.{u}) (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] [QuasiSeparatedSpace X]
    (r : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 r] :
    let i := unitsToPushforward (X.fromSpecResidueField (genericPoint X))
    ∃ (v : genericUnits X ⟶ divisorSheaf X) (hz : i ≫ v = 0),
      (ShortComplex.mk i v hz).ShortExact ∧ HasDivisorChartValues hLift K r v := by
  let : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  obtain ⟨v, hv, h⟩ := exists_divisorMap_exact_on_integral_affine_with_values hLift K r
  obtain ⟨hz, hs⟩ := shortExact_of_integralAffine (integralAffine_isCoverDense_of_smooth K r)
    (unitsToPushforward (X.fromSpecResidueField (genericPoint X))) v h
  exact ⟨v, hz, hs, hv⟩

/-- The étale divisor sequence of a smooth integral quasi-separated curve. -/
theorem exists_divisor_shortExact (hLift : AffineLifting.{u}) (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] [QuasiSeparatedSpace X]
    (r : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 r] :
    let i := unitsToPushforward (X.fromSpecResidueField (genericPoint X))
    ∃ (v : genericUnits X ⟶ divisorSheaf X) (hz : i ≫ v = 0),
      (ShortComplex.mk i v hz).ShortExact := by
  obtain ⟨v, hz, hs, _⟩ := exists_divisor_shortExact_with_values hLift K r
  exact ⟨v, hz, hs⟩

end PhilipponEtaleDivisorSequence
end


end


