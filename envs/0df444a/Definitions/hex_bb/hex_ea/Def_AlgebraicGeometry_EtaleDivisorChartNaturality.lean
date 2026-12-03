-- Prove2me | Definitions.hex_bb.hex_ea.Def_AlgebraicGeometry_EtaleDivisorChartNaturality
-- name    : AlgebraicGeometry_EtaleDivisorChartNaturality
-- status  : Definition
-- author  : @tomasz
-- created : 2026-12-02T22:35:29.511515+00:00
-- url     : https://prove2.me/theorems/bbeaace2-7bd5-516c-87c6-06cc1517a6ad
-- title:
--   Étale divisor maps on integral affine charts
-- statement:
--   The valuation map has the units as kernel, is locally surjective, and respects restriction between integral affine étale charts.
-- source:
--   Stacks Project, Theorem 59.68.1 and Section 33.44, https://stacks.math.columbia.edu/tag/03RH.

import Definitions.hex_d0.hex_3d.Def_AlgebraicGeometry_EtaleCohomologyRestrictionComposition
import Definitions.hex_8a.hex_e5.Def_AlgebraicGeometry_EtaleDivisorClassesDegree
import Definitions.hex_7a.hex_83.Def_AlgebraicGeometry_EtaleFieldUnitsGalois
import Definitions.hex_24.hex_40.Def_AlgebraicGeometry_EtaleKummerRestriction
import Definitions.hex_45.hex_56.Def_AlgebraicGeometry_EtaleTwoAffineFilteredCohomology
import Definitions.hex_6c.hex_1b.Def_AlgebraicGeometry_PrincipalDivisorScalarExtension
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Theorems.hex_b6.hex_eb.Thm_AlgebraicGeometry_Scheme_exists_etale_H_zero_preimage_of_filtered_coefficients
import Theorems.hex_55.hex_a9.Thm_AlgebraicGeometry_toENat_trdeg_residueField_eq_topologicalKrullDim_closure

noncomputable section

section

set_option synthInstance.maxHeartbeats 240000

set_option maxHeartbeats 750000

set_option linter.style.haveILetI false

attribute [local instance] etaleHasSheafify etaleHasExt etaleEnoughInjectives

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace PhilipponEtaleCoverRefinement

universe u
variable {U X Y : Scheme.{u}} {f : U ⟶ X} {p : Y ⟶ X} {j : U ⟶ Y}

/-- The graph of a factorization through a scheme over the base. -/
def factorGraph (h : j ≫ p = f) : U ⟶ pullback f p :=
  pullback.lift (𝟙 U) j ((Category.id_comp f).trans h.symm)

theorem factorGraph_isOpenImmersion (h : j ≫ p = f) [Etale f] [IsOpenImmersion j] :
    IsOpenImmersion (factorGraph h) := by
  have hfst : factorGraph h ≫ pullback.fst f p = 𝟙 U := pullback.lift_fst _ _ _
  have hsnd : factorGraph h ≫ pullback.snd f p = j := pullback.lift_snd _ _ _
  have : Mono (factorGraph h) := mono_of_mono_fac hfst
  have : Etale (factorGraph h ≫ pullback.snd f p) := hsnd.symm ▸ inferInstanceAs (Etale j)
  have : Etale (factorGraph h) := Etale.of_comp (factorGraph h) (pullback.snd f p)
  exact IsOpenImmersion.of_flat_of_mono _

theorem factorGraph_isClosedImmersion (h : j ≫ p = f) [IsSeparated p] :
    IsClosedImmersion (factorGraph h) := by
  have hfst : factorGraph h ≫ pullback.fst f p = 𝟙 U := pullback.lift_fst _ _ _
  have : Mono (factorGraph h) := mono_of_mono_fac hfst
  have : IsProper (factorGraph h ≫ pullback.fst f p) :=
    hfst.symm ▸ inferInstanceAs (IsProper (𝟙 U))
  exact (IsClosedImmersion.iff_isProper_and_mono (f := factorGraph h)).mpr
    ⟨IsProper.of_comp (factorGraph h) (pullback.fst f p), inferInstance⟩

/-- The open complement of the graph inside the changed étale cover. -/
def complement (h : j ≫ p = f) [IsSeparated p] : (pullback f p).Opens :=
  letI := factorGraph_isClosedImmersion h
  ⟨(Set.range (factorGraph h))ᶜ, (factorGraph h).isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The complementary sheets still cover the boundary of the open
factorization. -/
theorem boundary_subset_range_complement (h : j ≫ p = f) [Surjective f] [IsSeparated p] :
    (Set.range j)ᶜ ⊆ Set.range ((complement h).ι ≫ pullback.snd f p) := by
  intro y hy
  obtain ⟨v, hv⟩ := (inferInstance : Surjective (pullback.snd f p)).surj y
  have hvW : v ∈ complement h := by
    rintro ⟨x, rfl⟩
    have hsnd : factorGraph h ≫ pullback.snd f p = j := pullback.lift_snd _ _ _
    apply hy
    exact ⟨x, (congrArg (fun k : U ⟶ Y => k x) hsnd).symm.trans hv⟩
  exact ⟨⟨v, hvW⟩, hv⟩

theorem complement_etale (h : j ≫ p = f) [Etale f] [IsSeparated p] :
    Etale ((complement h).ι ≫ pullback.snd f p) := inferInstance

section Degree

open PhilipponEtaleGeometricStalks (geometricMap geometricMap_apply)

/-- Lifts of a specified scheme point through a morphism. -/
abbrev Lifts {S : Scheme.{u}} (f : U ⟶ X) (s : S ⟶ X) :=
  {g : S ⟶ U // g ≫ f = s}

/-- Lifts of the point with residue field the separable closure of `κ(x)`. -/
abbrev GeometricLifts (f : U ⟶ X) (x : X) :=
  Lifts f (geometricMap x)

/-- The locus where the geometric fiber admits at least `n` distinct points. -/
def geometricLiftLocus (f : U ⟶ X) (n : ℕ) : Set X :=
  {x | Nonempty (Fin n ↪ GeometricLifts f x)}

private theorem isOpenImmersion_section {S : Scheme.{u}} (p : U ⟶ S) [Etale p]
    (l : S ⟶ U) (hl : l ≫ p = 𝟙 S) : IsOpenImmersion l := by
  have : Mono l := mono_of_mono_fac hl
  have : Etale (l ≫ p) := hl.symm ▸ inferInstanceAs (Etale (𝟙 S))
  have : Etale l := Etale.of_comp l p
  exact IsOpenImmersion.of_flat_of_mono l

private theorem range_field_point {K : Type u} [Field K] (l : Spec (CommRingCat.of K) ⟶ U) :
    Set.range l = {l default} := by
  ext z
  simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨t, ht⟩ => ht.symm.trans (congrArg l (Subsingleton.elim t _)),
    fun hz => ⟨default, hz.symm⟩⟩

private theorem exists_section_at {K : Type u} [Field K] [IsSepClosed K]
    (p : U ⟶ Spec (CommRingCat.of K)) [Etale p] (y : U) :
    ∃ l : Spec (CommRingCat.of K) ⟶ U, l ≫ p = 𝟙 _ ∧ l default = y :=
  Scheme.exists_fac_of_etale_of_isSepClosed p (𝟙 _) y (Subsingleton.elim _ _)

/-- Over a separably closed field an étale scheme is discrete. -/
theorem discreteTopology_of_etale_field {K : Type u} [Field K] [IsSepClosed K]
    (p : U ⟶ Spec (CommRingCat.of K)) [Etale p] : DiscreteTopology U := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro y
  obtain ⟨l, hl, hy⟩ := exists_section_at p y
  have : IsOpenImmersion l := isOpenImmersion_section p l hl
  rw [← hy, ← range_field_point]
  exact l.isOpenMap.isOpen_range

/-- Points of an étale scheme over a separably closed field can be evaluated
over any extension field. The field of definition and the extension give
the same set of lifts. -/
noncomputable def liftToPointEquiv {K E : Type u} [Field K] [IsSepClosed K] [Field E]
    (p : U ⟶ Spec (CommRingCat.of K)) [Etale p] (a : K →+* E) :
    Lifts p (Spec.map (CommRingCat.ofHom a)) ≃ U := by
  let A := Spec.map (CommRingCat.ofHom a)
  have hFactor (l : Spec (CommRingCat.of K) ⟶ U) (hl : l ≫ p = 𝟙 _)
      (g : Lifts p A) (hg : g.val default = l default) : A ≫ l = g.val := by
    have : IsOpenImmersion l := isOpenImmersion_section p l hl
    have hRange : Set.range g.val ⊆ Set.range l := by
      rw [range_field_point, range_field_point, hg]
    let b := IsOpenImmersion.lift l g.val hRange
    have hb : b ≫ l = g.val := IsOpenImmersion.lift_fac _ _ _
    have hab : b = A := by
      calc
        b = b ≫ (l ≫ p) := by rw [hl, Category.comp_id]
        _ = A := by rw [← Category.assoc, hb, g.property]
    exact (congrArg (· ≫ l) hab).symm.trans hb
  apply Equiv.ofBijective (fun g : Lifts p A => g.val default)
  constructor
  · intro g h heq
    obtain ⟨l, hl, hpt⟩ := exists_section_at p (g.val default)
    exact Subtype.ext ((hFactor l hl g hpt.symm).symm.trans
      (hFactor l hl h (heq.symm.trans hpt.symm)))
  · intro y
    obtain ⟨l, hl, hy⟩ := exists_section_at p y
    exact ⟨⟨A ≫ l, by rw [Category.assoc, hl, Category.comp_id]⟩,
      (congrArg l (Subsingleton.elim _ _)).trans hy⟩

/-- Lifting a composited point is equivalent to lifting through the pullback. -/
def liftsPullbackEquiv {S T : Scheme.{u}} (f : U ⟶ X) (s : S ⟶ X) (a : T ⟶ S) :
    Lifts f (a ≫ s) ≃ Lifts (pullback.snd f s) a where
  toFun g := ⟨pullback.lift g.val a g.property, pullback.lift_snd _ _ _⟩
  invFun g := ⟨g.val ≫ pullback.fst f s, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, g.property]⟩
  left_inv g := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv g := Subtype.ext (pullback.hom_ext
    (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans g.property.symm))

/-- A separably closed base point identifies the lift sets of all its field
extensions with the underlying points of a single fiber scheme. -/
noncomputable def liftsEquivPointsOfFiber {K E : Type u} [Field K] [IsSepClosed K] [Field E]
    (f : U ⟶ X) [Etale f] (s : Spec (CommRingCat.of K) ⟶ X) (a : K →+* E) :
    Lifts f (Spec.map (CommRingCat.ofHom a) ≫ s) ≃ ↥(pullback f s) :=
  (liftsPullbackEquiv f s _).trans (liftToPointEquiv (pullback.snd f s) a)

private noncomputable def liftsEquivPointsOfOwnFiber {K : Type u} [Field K] [IsSepClosed K]
    (f : U ⟶ X) [Etale f] (s : Spec (CommRingCat.of K) ⟶ X) :
    Lifts f s ≃ ↥(pullback f s) := by
  have he : Spec.map (CommRingCat.ofHom (RingHom.id K)) ≫ s = s := by
    rw [show CommRingCat.ofHom (RingHom.id K) = 𝟙 _ from rfl, Spec.map_id, Category.id_comp]
  exact (Equiv.cast (congrArg (Lifts f) he.symm)).trans
    (liftsEquivPointsOfFiber f s (RingHom.id K))

theorem finite_geometricLifts (f : U ⟶ X) [Etale f] [QuasiCompact f] (x : X) :
    Finite (GeometricLifts f x) := by
  let S := Spec (CommRingCat.of (SeparableClosure (X.residueField x)))
  let s := geometricMap x
  let P := pullback f s
  let p : P ⟶ S := pullback.snd f s
  have : Etale p := inferInstanceAs (Etale (pullback.snd f s))
  have : QuasiCompact p := inferInstanceAs (QuasiCompact (pullback.snd f s))
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : DiscreteTopology P := discreteTopology_of_etale_field p
  have : Finite P := finite_of_compact_of_discrete
  exact Finite.of_injective _ (liftsEquivPointsOfOwnFiber f s).injective

/-- A quasi-compact étale morphism is locally quasi-finite. -/
theorem locallyQuasiFinite_of_quasiCompact_etale (f : U ⟶ X) [Etale f] [QuasiCompact f] :
    LocallyQuasiFinite f := by
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro x
  have := finite_geometricLifts f x
  let eval : GeometricLifts f x → ↥(f ⁻¹' ({x} : Set X)) := fun g =>
    ⟨g.val default, (congrArg (fun h : _ ⟶ X => h default) g.property).trans (geometricMap_apply x)⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_surjective eval
  intro y
  obtain ⟨g, hg, hy⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (geometricMap x) y.val
    ((Set.mem_singleton_iff.mp y.property).trans (geometricMap_apply x).symm)
  exact ⟨⟨g, hg⟩, Subtype.ext hy⟩

end Degree
end PhilipponEtaleCoverRefinement
end

end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

namespace PhilipponAlterationProjection

/-- A preimmersion into a field spectrum has reduced source, including the empty source. -/
lemma isReduced_of_preimmersion_to_field
    (K : Type u) [Field K] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of K)) [IsPreimmersion f] : IsReduced Z := by
  haveI (z : Z) : _root_.IsReduced (Z.presheaf.stalk z) := by
    have hfield : IsField ((Spec (.of K)).presheaf.stalk (f z)) :=
      isField_stalk_of_closure_mem_irreducibleComponents (Spec (.of K)) (f z) (by
        rw [Subsingleton.elim (f z) (genericPoint (Spec (.of K)))]
        simp only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
        exact genericPoint_spec (Spec (.of K)))
    letI : Field ((Spec (.of K)).presheaf.stalk (f z)) := hfield.toField
    let e := RingEquiv.ofBijective (f.stalkMap z).hom
      ⟨(f.stalkMap z).hom.injective, f.stalkMap_surjective z⟩
    exact isReduced_of_injective e.symm e.symm.injective
  exact isReduced_of_isReduced_stalk Z

/-- Preimmersions have geometrically reduced fibres. -/
lemma geometricallyReduced_of_preimmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsPreimmersion f] : GeometricallyReduced f := by
  constructor
  intro K _ y Z fst snd h
  haveI : IsPreimmersion snd :=
    MorphismProperty.of_isPullback h (inferInstance : IsPreimmersion f)
  exact isReduced_of_preimmersion_to_field K snd

/-- The canonical map from a local spectrum is flat. -/
lemma flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx]
  dsimp only [IsAffineOpen.fromSpecStalk]
  haveI : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    apply Flat.SpecMap_iff.mpr
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
    letI := hU.isLocalization_stalk ⟨x, hx⟩
    change (algebraMap Γ(X, U) (X.presheaf.stalk x)).Flat
    exact RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
  infer_instance

/-- The generic-point residue-field inclusion into an integral scheme is flat. -/
lemma flat_fromSpecResidueField_genericPoint (Y : Scheme.{u}) [IsIntegral Y] :
    Flat (Y.fromSpecResidueField (genericPoint Y)) := by
  have hbij : Function.Bijective (Y.residue (genericPoint Y)) :=
    ⟨(Y.residue (genericPoint Y)).hom.injective, Y.residue_surjective _⟩
  letI : IsIso (Y.residue (genericPoint Y)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  haveI := flat_fromSpecStalk Y (genericPoint Y)
  dsimp only [Scheme.fromSpecResidueField]
  infer_instance

/-- The generic fibre of a morphism between integral schemes is reduced. -/
lemma isReduced_genericFiber
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    (f : X ⟶ Y) : IsReduced (f.fiber (genericPoint Y)) := by
  letI : Flat (Y.fromSpecResidueField (genericPoint Y)) := flat_fromSpecResidueField_genericPoint Y
  letI : GeometricallyReduced (Y.fromSpecResidueField (genericPoint Y)) :=
    geometricallyReduced_of_preimmersion (Y.fromSpecResidueField (genericPoint Y))
  haveI : Flat (f.fiberι (genericPoint Y)) := by
    dsimp only [Scheme.Hom.fiberι]
    exact MorphismProperty.pullback_fst f (Y.fromSpecResidueField (genericPoint Y))
      (flat_fromSpecResidueField_genericPoint Y)
  haveI : GeometricallyReduced (f.fiberι (genericPoint Y)) := by
    dsimp only [Scheme.Hom.fiberι]
    exact MorphismProperty.pullback_fst f (Y.fromSpecResidueField (genericPoint Y))
      (geometricallyReduced_of_preimmersion (Y.fromSpecResidueField (genericPoint Y)))
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
    (f.fiberι (genericPoint Y))

/-- A dominant morphism maps the generic point of an integral source to that of its target. -/
lemma genericPoint_eq_of_dominant
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  have hg : IsGenericPoint (f (genericPoint X)) (Set.univ : Set Y) := by
    simpa only [Set.image_univ, f.denseRange.closure_range] using h
  exact hg.eq (genericPoint_spec Y)

/-- The generic fibre of a dominant morphism of integral schemes is irreducible. -/
lemma irreducibleSpace_genericFiber
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : IrreducibleSpace (f.fiber (genericPoint Y)) := by
  let z : f.fiber (genericPoint Y) :=
    (f.fiberHomeo (genericPoint Y)).symm
      ⟨genericPoint X, genericPoint_eq_of_dominant f⟩
  have hz : f.fiberι (genericPoint Y) z = genericPoint X :=
    f.fiberι_fiberHomeo_symm (genericPoint Y) _
  have hgen : IsGenericPoint z (Set.univ : Set (f.fiber (genericPoint Y))) := by
    rw [isGenericPoint_iff_specializes]
    intro w
    simp only [Set.mem_univ, iff_true]
    apply (f.fiberι (genericPoint Y)).isEmbedding.isInducing.specializes_iff.mp
    rw [hz]
    exact genericPoint_specializes _
  exact (irreducibleSpace_def _).mpr hgen.isIrreducible

/-- The generic fibre of a dominant morphism of integral schemes is integral. -/
lemma isIntegral_genericFiber
    {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : IsIntegral (f.fiber (genericPoint Y)) := by
  letI := isReduced_genericFiber f
  letI := irreducibleSpace_genericFiber f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end PhilipponAlterationProjection
end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

namespace PhilipponAlterationProjection

/-- A flat preimmersion induces isomorphisms on local rings. -/
lemma isIso_stalkMap_of_flat_preimmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [IsPreimmersion f] (x : X) :
    IsIso (f.stalkMap x) := by
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  have hff : RingHom.FaithfullyFlat (f.stalkMap x).hom := this
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨hff.injective, f.stalkMap_surjective x⟩

/-- The generic-fibre inclusion preserves all local rings. -/
lemma isIso_stalkMap_genericFiber
    {X Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y)
    (x : f.fiber (genericPoint Y)) : IsIso ((f.fiberι (genericPoint Y)).stalkMap x) := by
  haveI : Flat (f.fiberι (genericPoint Y)) :=
    MorphismProperty.pullback_fst f (Y.fromSpecResidueField (genericPoint Y))
      (flat_fromSpecResidueField_genericPoint Y)
  exact isIso_stalkMap_of_flat_preimmersion (f.fiberι (genericPoint Y)) x

/-- Normal local rings are retained in the generic fibre. -/
lemma integrallyClosed_stalk_genericFiber
    {X Y : Scheme.{u}} [IsIntegral Y] (f : X ⟶ Y)
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (z : f.fiber (genericPoint Y)) :
    IsIntegrallyClosed ((f.fiber (genericPoint Y)).presheaf.stalk z) := by
  letI := hnormal (f.fiberι (genericPoint Y) z)
  letI : IsIso ((f.fiberι (genericPoint Y)).stalkMap z) := isIso_stalkMap_genericFiber f z
  exact IsIntegrallyClosed.of_equiv
    (asIso ((f.fiberι (genericPoint Y)).stalkMap z)).commRingCatIsoToRingEquiv

end PhilipponAlterationProjection
end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
noncomputable section
namespace PhilipponAlterationProjection

abbrev residueAlgebra {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) : Algebra K (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ x trivial ≫ X.residue x).hom.toAlgebra

lemma preimage_residue_comp {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) :
    Spec.preimage (X.fromSpecResidueField x ≫ f) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ x trivial ≫ X.residue x := by
  apply Spec.map_injective
  rw [Spec.map_preimage]
  apply ext_of_isAffine
  simp only [Scheme.fromSpecResidueField, Scheme.Hom.comp_appTop,
    Scheme.fromSpecStalk_appTop]
  have ht : (Spec.map (Scheme.ΓSpecIso (.of K)).inv).appTop =
      (Scheme.ΓSpecIso Γ(Spec (.of K), ⊤)).inv := by
    apply (cancel_epi (Scheme.ΓSpecIso (.of K)).inv).mp
    exact (Scheme.ΓSpecIso_inv_naturality (Scheme.ΓSpecIso (.of K)).inv).symm
  simp
  simp only [Scheme.Hom.appTop] at ht ⊢
  rw [ht]

lemma residue_tower {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) (x : X) :
    letI := residueAlgebra g (f x)
    letI := residueAlgebra (f ≫ g) x
    letI := (f.residueFieldMap x).hom.toAlgebra
    IsScalarTower K (Y.residueField (f x)) (X.residueField x) := by
  letI := residueAlgebra g (f x)
  letI := residueAlgebra (f ≫ g) x
  letI := (f.residueFieldMap x).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  simp only [RingHom.algebraMap_toAlgebra]
  have h := congrArg Spec.preimage
    (congrArg (fun a => a ≫ g)
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x))
  simp only [Category.assoc, Spec.preimage_comp, Spec.preimage_map,
    preimage_residue_comp] at h
  exact congrArg CommRingCat.Hom.hom h.symm

lemma isIso_residueFieldMap_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsPreimmersion f] (x : X) : IsIso (f.residueFieldMap x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(f.residueFieldMap x).hom.injective, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := X.residue_surjective x z
  obtain ⟨b, hb⟩ := f.stalkMap_surjective x a
  refine ⟨Y.residue (f x) b, ?_⟩
  have h := congrArg (fun t : Y.presheaf.stalk (f x) ⟶ X.residueField x => t b)
    (Scheme.residue_residueFieldMap f x)
  simpa [hb, ha] using h


lemma dimension_eq_of_open_immersion {K : Type u} [Field K]
    {U W : Scheme.{u}} [IsIntegral U] [IsIntegral W]
    (f : U ⟶ W) [IsOpenImmersion f]
    (d : W ⟶ Spec (.of K)) [LocallyOfFiniteType d] :
    topologicalKrullDim U = topologicalKrullDim W := by
  let u := genericPoint U
  let L := W.residueField (f u)
  let E := U.residueField u
  letI : Algebra K L := residueAlgebra d (f u)
  letI : Algebra K E := residueAlgebra (f ≫ d) u
  letI : Algebra L E := (f.residueFieldMap u).hom.toAlgebra
  letI : IsScalarTower K L E := residue_tower f d u
  letI : IsIso (f.residueFieldMap u) := isIso_residueFieldMap_of_isPreimmersion f u
  let e : L ≃ₐ[K] E := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K L E)
    (ConcreteCategory.bijective_of_isIso (f.residueFieldMap u))
  have he : Algebra.trdeg K L = Algebra.trdeg K E := e.trdeg_eq
  have hW := toENat_trdeg_residueField_eq_topologicalKrullDim_closure d (f u)
  have hU := toENat_trdeg_residueField_eq_topologicalKrullDim_closure (f ≫ d) u
  have hgen : f u = genericPoint W := genericPoint_eq_of_isOpenImmersion f
  have hclW : closure ({f u} : Set W) = Set.univ := by rw [hgen]; exact genericPoint_spec W
  have hclU : closure ({u} : Set U) = Set.univ := genericPoint_spec U
  have hdW : topologicalKrullDim W = topologicalKrullDim (closure ({f u} : Set W)) := by
    rw [hclW]
    exact (IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ W)
      (Homeomorph.Set.univ W).isHomeomorph).symm
  have hdU : topologicalKrullDim U = topologicalKrullDim (closure ({u} : Set U)) := by
    rw [hclU]
    exact (IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ U)
      (Homeomorph.Set.univ U).isHomeomorph).symm
  rw [hdU, hdW, ← hU, ← hW]
  change (Cardinal.toENat (Algebra.trdeg K E) : WithBot ℕ∞) =
    (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞)
  rw [he]

lemma dimension_eq_card_of_function_field_basis {K : Type u} [Field K]
    {X : Scheme.{u}} [IsIntegral X]
    (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] (S : Finset X.functionField)
    (hS : letI : Algebra K X.functionField :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
        X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra
      IsTranscendenceBasis K ((↑) : S → X.functionField)) :
    topologicalKrullDim X = (Fintype.card S : WithBot ℕ∞) := by
  letI : Algebra K X.functionField :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
      X.presheaf.germ ⊤ (genericPoint X) trivial).hom.toAlgebra
  let L := X.residueField (genericPoint X)
  letI : Algebra K L := residueAlgebra π (genericPoint X)
  letI : Algebra X.functionField L := (X.residue (genericPoint X)).hom.toAlgebra
  letI : IsScalarTower K X.functionField L := by
    apply IsScalarTower.of_algebraMap_eq'
    rfl
  have hbij : Function.Bijective (X.residue (genericPoint X)) :=
    ⟨(X.residue (genericPoint X)).hom.injective, X.residue_surjective _⟩
  let e : X.functionField ≃ₐ[K] L :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom K X.functionField L) hbij
  have he : Algebra.trdeg K X.functionField = Algebra.trdeg K L := e.trdeg_eq
  have hd := toENat_trdeg_residueField_eq_topologicalKrullDim_closure π (genericPoint X)
  have hcl : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  have hdim : topologicalKrullDim X = topologicalKrullDim (closure ({genericPoint X} : Set X)) := by
    rw [hcl]
    exact (IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ X)
      (Homeomorph.Set.univ X).isHomeomorph).symm
  rw [hdim, ← hd]
  change (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) = _
  rw [← he, ← hS.cardinalMk_eq_trdeg]
  simp

end PhilipponAlterationProjection
end

end


section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
noncomputable section

namespace PhilipponAlterationProjection

lemma isDominant_genericFiberι
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] : IsDominant (f.fiberι (genericPoint Y)) := by
  constructor
  rw [denseRange_iff_closure_range]
  have hmem : genericPoint X ∈ Set.range (f.fiberι (genericPoint Y)) := by
    refine ⟨(f.fiberHomeo (genericPoint Y)).symm
      ⟨genericPoint X, genericPoint_eq_of_dominant f⟩, ?_⟩
    exact f.fiberι_fiberHomeo_symm _ _
  have hsub : ({genericPoint X} : Set X) ⊆ Set.range (f.fiberι (genericPoint Y)) :=
    Set.singleton_subset_iff.mpr hmem
  have hcl : closure ({genericPoint X} : Set X) = Set.univ := genericPoint_spec X
  apply Set.eq_univ_of_forall
  intro x
  exact closure_mono hsub (hcl.symm ▸ Set.mem_univ x)

lemma residue_base_tower {K F : Type u} [Field K] [Field F] [Algebra K F]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) (x : X) :
    letI := residueAlgebra s x
    letI := residueAlgebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) x
    IsScalarTower K F (X.residueField x) := by
  letI := residueAlgebra s x
  letI := residueAlgebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) x
  apply IsScalarTower.of_algebraMap_eq'
  simp only [RingHom.algebraMap_toAlgebra]
  have h := Spec.preimage_comp (X.fromSpecResidueField x ≫ s)
    (Spec.map (CommRingCat.ofHom (algebraMap K F)))
  rw [Spec.preimage_map] at h
  simp only [Category.assoc, preimage_residue_comp] at h
  exact congrArg CommRingCat.Hom.hom h

lemma dimension_eq_trdeg_of_genericPoint {K : Type u} [Field K]
    {X : Scheme.{u}} [IsIntegral X] (c : X ⟶ Spec (.of K)) [LocallyOfFiniteType c]
    (x : X) (hx : x = genericPoint X) :
    letI := residueAlgebra c x
    topologicalKrullDim X = (Cardinal.toENat (Algebra.trdeg K (X.residueField x)) : WithBot ℕ∞) := by
  letI := residueAlgebra c x
  have h := toENat_trdeg_residueField_eq_topologicalKrullDim_closure c x
  have hcl : closure ({x} : Set X) = Set.univ := by rw [hx]; exact genericPoint_spec X
  have hd : topologicalKrullDim X = topologicalKrullDim (closure ({x} : Set X)) := by
    rw [hcl]
    exact (IsHomeomorph.topologicalKrullDim_eq (Homeomorph.Set.univ X)
      (Homeomorph.Set.univ X).isHomeomorph).symm
  exact hd.trans h.symm

/-- Dimensions add along the actual generic fibre, with the structure-field maps retained. -/
theorem dimension_eq_add_genericFiber
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (c : Y ⟶ Spec (.of K)) [LocallyOfFiniteType c]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f] :
    topologicalKrullDim X = topologicalKrullDim Y +
      topologicalKrullDim (f.fiber (genericPoint Y)) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ c)
  let η := genericPoint Y
  let F := Y.residueField η
  let C := f.fiber η
  let s : C ⟶ Spec F := f.fiberToSpecResidueField η
  let t : C ⟶ X := f.fiberι η
  letI : IsIntegral C := isIntegral_genericFiber f
  letI : IsDominant t := isDominant_genericFiberι f
  let u := genericPoint C
  let z := t u
  let E := C.residueField u
  let L := X.residueField z
  letI : Algebra K F := residueAlgebra c η
  letI : Algebra F E := residueAlgebra s u
  letI : Algebra K E := residueAlgebra (t ≫ (f ≫ c)) u
  letI : Algebra K L := residueAlgebra (f ≫ c) z
  letI : Algebra L E := (t.residueFieldMap u).hom.toAlgebra
  letI : IsScalarTower K L E := residue_tower t (f ≫ c) u
  have hbase : t ≫ (f ≫ c) = s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    change f.fiberι η ≫ (f ≫ c) =
      f.fiberToSpecResidueField η ≫ Spec.map
        ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop ≫
          Y.presheaf.germ ⊤ η trivial ≫ Y.residue η)
    rw [← preimage_residue_comp, Spec.map_preimage, ← Category.assoc, f.fiber_fac]
    exact Category.assoc _ _ _
  letI : IsScalarTower K F E := by
    apply IsScalarTower.of_algebraMap_eq'
    have hmap : (algebraMap F E).comp (algebraMap K F) =
        (residueAlgebra (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) u).algebraMap := by
      letI : Algebra K E := residueAlgebra
        (s ≫ Spec.map (CommRingCat.ofHom (algebraMap K F))) u
      letI : IsScalarTower K F E := residue_base_tower (K := K) (F := F) s u
      exact (IsScalarTower.algebraMap_eq K F E).symm
    exact (hmap.trans (congrArg (fun a => (residueAlgebra a u).algebraMap) hbase.symm)).symm
  letI : IsIso (t.residueFieldMap u) := isIso_residueFieldMap_of_isPreimmersion t u
  let e : L ≃ₐ[K] E := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K L E)
    (ConcreteCategory.bijective_of_isIso (t.residueFieldMap u))
  have he : Algebra.trdeg K L = Algebra.trdeg K E := e.trdeg_eq
  letI : LocallyOfFiniteType s := MorphismProperty.pullback_snd f
    (Y.fromSpecResidueField η) (inferInstance : LocallyOfFiniteType f)
  have hX := dimension_eq_trdeg_of_genericPoint (f ≫ c) z (genericPoint_eq_of_dominant t)
  have hY := dimension_eq_trdeg_of_genericPoint c η rfl
  have hC := dimension_eq_trdeg_of_genericPoint (K := F) s u rfl
  rw [hX, hY, hC]
  change (Cardinal.toENat (Algebra.trdeg K L) : WithBot ℕ∞) =
    (Cardinal.toENat (Algebra.trdeg K F) : WithBot ℕ∞) +
      (Cardinal.toENat (Algebra.trdeg F E) : WithBot ℕ∞)
  rw [he, ← trdeg_add_eq K F (A := E)]
  simp only [map_add, WithBot.coe_add]

end PhilipponAlterationProjection
end

end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open PhilipponCurvePrincipalDivisor (includeGlobalUnits principalDivisor pullbackFunctionField)

namespace PhilipponEtaleChartDivisor

universe u

local instance (X : Scheme.{u}) [IsIntegral X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨genericPoint X, trivial⟩⟩

private theorem subsingleton_genericFiber {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] : Subsingleton (f.fiber (genericPoint X)) := by
  let T := f.fiber (genericPoint X)
  let : IsIntegral T := PhilipponAlterationProjection.isIntegral_genericFiber f
  let : DiscreteTopology T := inferInstanceAs (DiscreteTopology (f.fiber (genericPoint X)))
  exact Set.subsingleton_univ_iff.mp (DiscreteTopology.isDiscrete.subsingleton_of_isPreirreducible
    (IrreducibleSpace.isIrreducible_univ T).isPreirreducible)

private noncomputable def genericFiberFunctionFieldEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] (f : Y ⟶ X) [IsDominant f] :
    let : IsIntegral (f.fiber (genericPoint X)) := PhilipponAlterationProjection.isIntegral_genericFiber f
    Y.functionField ≃+* (f.fiber (genericPoint X)).functionField := by
  intro _
  let T := f.fiber (genericPoint X)
  let j := f.fiberι (genericPoint X)
  let : IsDominant j := PhilipponAlterationProjection.isDominant_genericFiberι f
  let z := genericPoint T
  have hη : j z = genericPoint Y := PhilipponGenericDominance.genericPoint_eq_of_dominant j
  let : IsIso (j.stalkMap z) := PhilipponAlterationProjection.isIso_stalkMap_genericFiber f z
  exact (Y.presheaf.stalkCongr (Inseparable.of_eq hη.symm) ≪≫ asIso (j.stalkMap z)).commRingCatIsoToRingEquiv

/-- Restriction to the generic point identifies sections on the generic
fiber of a dominant integral locally quasi-finite chart with its function field. -/
noncomputable def genericFiberSectionsEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] : Γ(f.fiber (genericPoint X), ⊤) ≃+* Y.functionField := by
  let T := f.fiber (genericPoint X)
  let : IsIntegral T := PhilipponAlterationProjection.isIntegral_genericFiber f
  let : Subsingleton T := subsingleton_genericFiber f
  have hs : Function.Surjective (T.germToFunctionField ⊤) := by
    intro b
    obtain ⟨U, hzU, c, hc⟩ := T.presheaf.exists_germ_eq b
    have hU : U = ⊤ := by
      ext z
      rw [Subsingleton.elim z (genericPoint T)]
      exact iff_true_intro hzU
    subst U
    exact ⟨c, hc⟩
  let eΓ := RingEquiv.ofBijective (T.germToFunctionField ⊤).hom
    ⟨T.germToFunctionField_injective ⊤, hs⟩
  exact eΓ.trans (genericFiberFunctionFieldEquiv f).symm

private theorem genericFiberSectionsEquiv_pullback {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] (a : Γ(f.fiber (genericPoint X), ⊤)) :
    let : IsIntegral (f.fiber (genericPoint X)) := PhilipponAlterationProjection.isIntegral_genericFiber f
    let : IsDominant (f.fiberι (genericPoint X)) := PhilipponAlterationProjection.isDominant_genericFiberι f
    pullbackFunctionField (f.fiberι (genericPoint X)) (genericFiberSectionsEquiv f a) =
      (f.fiber (genericPoint X)).germToFunctionField ⊤ a := by
  intro _ _
  exact (genericFiberFunctionFieldEquiv f).apply_symm_apply _

theorem genericFiberSectionsEquiv_appTop {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] (a : Γ(Y, ⊤)) :
    genericFiberSectionsEquiv f ((f.fiberι (genericPoint X)).appTop a) = Y.germToFunctionField ⊤ a := by
  let : IsIntegral (f.fiber (genericPoint X)) := PhilipponAlterationProjection.isIntegral_genericFiber f
  let : IsDominant (f.fiberι (genericPoint X)) := PhilipponAlterationProjection.isDominant_genericFiberι f
  apply (pullbackFunctionField (f.fiberι (genericPoint X))).injective
  rw [genericFiberSectionsEquiv_pullback, PhilipponCurvePrincipalDivisor.pullbackFunctionField_appTop]

/-- The function-field identification respects restriction from the chart. -/
theorem exists_genericFiberSectionsEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    ∃ e : Γ(f.fiber (genericPoint X), ⊤) ≃+* Y.functionField,
      ∀ a : Γ(Y, ⊤), e ((f.fiberι (genericPoint X)).appTop a) = Y.germToFunctionField ⊤ a :=
  ⟨genericFiberSectionsEquiv f, genericFiberSectionsEquiv_appTop f⟩

/-- Pullback on the generic fibers of two integral charts agrees with the
function-field map of the chart morphism. -/
theorem genericFiberSectionsEquiv_naturality {X Y Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    (f : Y ⟶ X) (b : Z ⟶ X)
    [IsDominant f] [IsDominant b] [LocallyQuasiFinite f] [LocallyQuasiFinite b]
    (g : Y ⟶ Z) [IsDominant g] (k : f.fiber (genericPoint X) ⟶ b.fiber (genericPoint X))
    (hk : k ≫ b.fiberι (genericPoint X) = f.fiberι (genericPoint X) ≫ g)
    (a : Γ(b.fiber (genericPoint X), ⊤)) :
    genericFiberSectionsEquiv f (k.appTop a) = pullbackFunctionField g (genericFiberSectionsEquiv b a) := by
  let Y' := f.fiber (genericPoint X)
  let Z' := b.fiber (genericPoint X)
  let jY : Y' ⟶ Y := f.fiberι (genericPoint X)
  let jZ : Z' ⟶ Z := b.fiberι (genericPoint X)
  let : IsIntegral Y' := PhilipponAlterationProjection.isIntegral_genericFiber f
  let : IsIntegral Z' := PhilipponAlterationProjection.isIntegral_genericFiber b
  let : IsDominant jY := PhilipponAlterationProjection.isDominant_genericFiberι f
  let : IsDominant jZ := PhilipponAlterationProjection.isDominant_genericFiberι b
  let : Subsingleton Z' := subsingleton_genericFiber b
  let : Surjective k := ⟨fun z => ⟨genericPoint Y', Subsingleton.elim _ z⟩⟩
  apply (pullbackFunctionField jY).injective
  rw [genericFiberSectionsEquiv_pullback f, ← PhilipponCurvePrincipalDivisor.pullbackFunctionField_appTop,
    ← genericFiberSectionsEquiv_pullback b]
  change ((pullbackFunctionField k).comp (pullbackFunctionField jZ)) (genericFiberSectionsEquiv b a) =
    ((pullbackFunctionField jY).comp (pullbackFunctionField g)) (genericFiberSectionsEquiv b a)
  rw [← PhilipponCurvePrincipalDivisor.pullbackFunctionField_comp,
    ← PhilipponCurvePrincipalDivisor.pullbackFunctionField_comp]
  exact congrArg (fun m : Z.functionField →+* Y'.functionField => m (genericFiberSectionsEquiv b a))
    (PhilipponCurvePrincipalDivisor.pullbackFunctionField_congr hk)

/-- Generic-fiber units identified with nonzero rational functions on an integral chart. -/
noncomputable def genericFiberUnitsEquiv {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ) ≃+ Additive Y.functionFieldˣ :=
  (Units.mapEquiv (genericFiberSectionsEquiv f).toMulEquiv).toAdditive

/-- The divisor on an integral chart of a unit on its generic fiber. -/
noncomputable def divisorOnChart {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [NoetherianSpace Y] (hY : topologicalKrullDim Y ≤ 1)
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ) →+ (closedPoints Y →₀ ℤ) :=
  (principalDivisor Y hY).comp (genericFiberUnitsEquiv f).toAddMonoidHom

/-- On a regular integral curve chart, the divisor of a generic-fiber unit
has kernel equal to the regular units and locally realizes every divisor. -/
theorem exact_and_locally_surjective_divisorOnChart {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (hY : topologicalKrullDim Y = 1) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    let i := (Units.map (f.fiberι (genericPoint X)).appTop.hom.toMonoidHom).toAdditive
    Function.Injective i ∧ Function.Exact i (divisorOnChart hY.le f) ∧
      ∀ (b : closedPoints Y →₀ ℤ) (y : Y),
        ∃ (a : Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ)) (U : Y.Opens), y ∈ U ∧
          ∀ x : closedPoints Y, x.val ∈ U → divisorOnChart hY.le f a x = b x := by
  let i := (Units.map (f.fiberι (genericPoint X)).appTop.hom.toMonoidHom).toAdditive
  let u := genericFiberUnitsEquiv f
  have hi (a : Additive (Γ(Y, ⊤)ˣ)) : u (i a) = includeGlobalUnits Y a :=
    Units.ext (genericFiberSectionsEquiv_appTop f a.toMul)
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply PhilipponCurvePrincipalDivisor.injective_includeGlobalUnits Y
    rw [← hi a, ← hi b, hab]
  · intro a
    change principalDivisor Y hY.le (u a) = 0 ↔ ∃ b, i b = a
    rw [PhilipponCurvePrincipalDivisor.exact_principalDivisor_of_regular Y hY.le hreg]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, u.injective ((hi b).trans hb)⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, (hi b).symm⟩
  · intro b y
    obtain ⟨a, U, hy, ha⟩ := PhilipponCurvePrincipalDivisor.exists_principalDivisor_eq_on_open
      Y hY hreg b y
    refine ⟨u.symm a, U, hy, fun x hx => ?_⟩
    change principalDivisor Y hY.le (u (u.symm a)) x = b x
    rw [u.apply_symm_apply]
    exact ha x hx

theorem exists_exact_and_locally_surjective_divisorOnChart {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (hY : topologicalKrullDim Y = 1) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (f : Y ⟶ X) [IsDominant f] [LocallyQuasiFinite f] :
    let i := (Units.map (f.fiberι (genericPoint X)).appTop.hom.toMonoidHom).toAdditive
    ∃ d : Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ) →+ (closedPoints Y →₀ ℤ),
      Function.Injective i ∧ Function.Exact i d ∧
        ∀ (b : closedPoints Y →₀ ℤ) (y : Y),
          ∃ (a : Additive (Γ(f.fiber (genericPoint X), ⊤)ˣ)) (U : Y.Opens), y ∈ U ∧
            ∀ x : closedPoints Y, x.val ∈ U → d a x = b x :=
  ⟨divisorOnChart hY.le f, exact_and_locally_surjective_divisorOnChart hY hreg f⟩

end PhilipponEtaleChartDivisor
end


section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PhilipponCurvePrincipalDivisor (principalDivisor pullbackFunctionField)
open PhilipponEtaleAffineSections (sectionsAt)
open PhilipponEtaleBaseChangeComparison (baseChange map_isPullback)
open PhilipponEtaleChartDivisor (divisorOnChart genericFiberUnitsEquiv)
open PhilipponEtaleClosedPushforward (pushforward)
open PhilipponEtaleCurveDivisorReduction (divisorSheaf)
open PhilipponEtaleDivisorSections (divisorSectionsEquiv)
open PhilipponEtaleTwoAffineFilteredSections (AffineLifting)
open PhilipponKummerBaseChange (unitsToPushforward)
open PhilipponKummerSequence (units)

namespace PhilipponEtaleDivisorChartExactness

universe u

/-- The direct image of units on the generic point. -/
noncomputable def genericUnits (X : Scheme.{u}) [IsIntegral X] :=
  (pushforward (X.fromSpecResidueField (genericPoint X))).obj
    (units (Spec (X.residueField (genericPoint X))))

/-- The divisor of a generic unit on an integral affine étale chart. -/
noncomputable def divisorAt (hLift : AffineLifting.{u}) {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [JacobsonSpace X] [IsAffine Y] [IsLocallyNoetherian Y]
    [NoetherianSpace Y] (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f]
    [IsDominant f] (hY : topologicalKrullDim Y ≤ 1) :
    (sectionsAt f).obj (genericUnits X) ⟶ (sectionsAt f).obj (divisorSheaf X) :=
  AddCommGrpCat.ofHom ((divisorSectionsEquiv hLift f).symm.toAddMonoidHom.comp (divisorOnChart hY f))

/-- Restriction of generic units between integral étale charts is pullback of rational functions. -/
theorem genericFiberUnitsEquiv_restrict {X : Scheme.{u}} [IsIntegral X]
    {U V : X.Etale} (g : U ⟶ V)
    [IsIntegral U.left] [IsIntegral V.left] [IsLocallyNoetherian U.left] [IsLocallyNoetherian V.left]
    [LocallyQuasiFinite U.hom] [LocallyQuasiFinite V.hom]
    [IsDominant U.hom] [IsDominant V.hom] [IsDominant g.left]
    (z : (sectionsAt V.hom).obj (genericUnits X)) :
    genericFiberUnitsEquiv (X := X) (Y := U.left) U.hom ((genericUnits X).obj.map g.op z) =
      (Units.map (pullbackFunctionField g.left).toMonoidHom).toAdditive
        (genericFiberUnitsEquiv (X := X) (Y := V.left) V.hom z) := by
  let j := X.fromSpecResidueField (genericPoint X)
  let k := ((baseChange j).map g).left
  have hk : k ≫ V.hom.fiberι (genericPoint X) = U.hom.fiberι (genericPoint X) ≫ g.left :=
    (map_isPullback j g).w.symm
  let a : Additive (Γ(V.hom.fiber (genericPoint X), ⊤)ˣ) := z
  apply Units.ext
  exact PhilipponEtaleChartDivisor.genericFiberSectionsEquiv_naturality (X := X) (Y := U.left) (Z := V.left)
    U.hom V.hom g.left k hk (a.toMul : Γ(V.hom.fiber (genericPoint X), ⊤))

theorem divisorSectionsEquiv_divisorAt (hLift : AffineLifting.{u}) {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [JacobsonSpace X] [IsAffine Y] [IsLocallyNoetherian Y]
    [NoetherianSpace Y] (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f]
    [IsDominant f] (hY : topologicalKrullDim Y ≤ 1) (a : (sectionsAt f).obj (genericUnits X)) :
    divisorSectionsEquiv hLift f (divisorAt hLift f hY a) = divisorOnChart hY f a :=
  (divisorSectionsEquiv hLift f).apply_symm_apply _

/-- The same divisor maps give injectivity, exactness, and local surjectivity on each chart. -/
theorem divisorAt_exact_and_locally_surjective (hLift : AffineLifting.{u})
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [JacobsonSpace X]
    [IsAffine Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f] [IsDominant f]
    (hY : topologicalKrullDim Y = 1) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) :
    let i := (sectionsAt f).map (unitsToPushforward (X.fromSpecResidueField (genericPoint X)))
    Function.Injective i ∧ Function.Exact i (divisorAt hLift f hY.le) ∧
      ∀ (s : (sectionsAt f).obj (divisorSheaf X)) (y : Y),
        ∃ (a : (sectionsAt f).obj (genericUnits X)) (U : Y.Opens), y ∈ U ∧
          ∀ x : closedPoints Y, x.val ∈ U →
            divisorSectionsEquiv hLift f (divisorAt hLift f hY.le a) x = divisorSectionsEquiv hLift f s x := by
  let e := divisorSectionsEquiv hLift f
  let d := divisorOnChart hY.le f
  obtain ⟨hi, hd, hl⟩ := PhilipponEtaleChartDivisor.exact_and_locally_surjective_divisorOnChart hY hreg f
  refine ⟨hi, ?_, ?_⟩
  · intro a
    change e.symm (d a) = 0 ↔ _
    have hz : e.symm (d a) = 0 ↔ d a = 0 := by rw [← e.symm.map_zero, e.symm.injective.eq_iff]
    exact hz.trans (hd a)
  · intro s y
    obtain ⟨a, U, hy, ha⟩ := hl (e s) y
    refine ⟨a, U, hy, fun x hx => ?_⟩
    rw [divisorSectionsEquiv_divisorAt]
    exact ha x hx

/-- On an integral affine étale chart of a regular curve, the divisor map
on sections of the generic units has kernel the regular units. Every divisor
section agrees near each point with the image of a generic unit. -/
theorem exists_divisor_on_affine_etale_chart (hLift : AffineLifting.{u})
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [JacobsonSpace X]
    [IsAffine Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    (f : Y ⟶ X) [Etale f] [LocallyQuasiFinite f] [QuasiCompact f] [IsDominant f]
    (hY : topologicalKrullDim Y = 1) (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) :
    let i := (sectionsAt f).map (unitsToPushforward (X.fromSpecResidueField (genericPoint X)))
    ∃ v : (sectionsAt f).obj (genericUnits X) ⟶ (sectionsAt f).obj (divisorSheaf X),
      Function.Injective i ∧ Function.Exact i v ∧
        ∀ (s : (sectionsAt f).obj (divisorSheaf X)) (y : Y),
          ∃ (a : (sectionsAt f).obj (genericUnits X)) (U : Y.Opens), y ∈ U ∧
            ∀ x : closedPoints Y, x.val ∈ U →
              divisorSectionsEquiv hLift f (v a) x = divisorSectionsEquiv hLift f s x :=
  ⟨divisorAt hLift f hY.le, divisorAt_exact_and_locally_surjective hLift f hY hreg⟩

/-- The divisor maps commute with restriction between integral affine étale charts of regular curves. -/
theorem divisorAt_naturality (hLift : AffineLifting.{u}) {X : Scheme.{u}} [IsIntegral X] [JacobsonSpace X]
    {U V : X.Etale} (g : U ⟶ V)
    [IsIntegral U.left] [IsIntegral V.left] [IsAffine U.left] [IsAffine V.left]
    [IsLocallyNoetherian U.left] [IsLocallyNoetherian V.left] [NoetherianSpace U.left] [NoetherianSpace V.left]
    [LocallyQuasiFinite U.hom] [LocallyQuasiFinite V.hom] [QuasiCompact U.hom] [QuasiCompact V.hom]
    [IsDominant U.hom] [IsDominant V.hom]
    (hU : topologicalKrullDim U.left = 1) (hV : topologicalKrullDim V.left = 1)
    (hrU : ∀ y : U.left, IsRegularLocalRing (U.left.presheaf.stalk y))
    (hrV : ∀ y : V.left, IsRegularLocalRing (V.left.presheaf.stalk y)) :
    (genericUnits X).obj.map g.op ≫ divisorAt hLift (X := X) (Y := U.left) U.hom hU.le =
      divisorAt hLift (X := X) (Y := V.left) V.hom hV.le ≫ (divisorSheaf X).obj.map g.op := by
  let f : U.left ⟶ X := U.hom
  let b : V.left ⟶ X := V.hom
  let q : U.left ⟶ V.left := g.left
  let : Etale q := inferInstanceAs (Etale g.left)
  let : IsDominant q := ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace q q.isOpenMap⟩
  let : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace b
  let D := divisorSheaf X
  let P := genericUnits X
  let du := divisorAt hLift f hU.le
  let dv := divisorAt hLift b hV.le
  apply ConcreteCategory.hom_ext
  intro a
  change du (P.obj.map g.op a) = D.obj.map g.op (dv a)
  apply (divisorSectionsEquiv hLift f).injective
  ext y
  have hy : IsClosed ({q y.val} : Set V.left) := q.closePoints_subset_preimage_closedPoints y.property
  let z : closedPoints V.left := ⟨q y.val, hy⟩
  have ha : genericFiberUnitsEquiv f (P.obj.map g.op a) =
      (Units.map (pullbackFunctionField q).toMonoidHom).toAdditive (genericFiberUnitsEquiv b a) :=
    genericFiberUnitsEquiv_restrict g a
  calc
    divisorSectionsEquiv hLift f (du (P.obj.map g.op a)) y =
        principalDivisor U.left hU.le (genericFiberUnitsEquiv f (P.obj.map g.op a)) y :=
      congrArg (fun d : closedPoints U.left →₀ ℤ => d y)
        (divisorSectionsEquiv_divisorAt hLift f hU.le (P.obj.map g.op a))
    _ = principalDivisor V.left hV.le (genericFiberUnitsEquiv b a) z := by
      rw [ha]
      exact PhilipponCurvePrincipalDivisor.principalDivisor_pullback_apply_of_regular
        hV hU hrV hrU q y hy (genericFiberUnitsEquiv b a)
    _ = divisorSectionsEquiv hLift b (dv a) z :=
      (congrArg (fun d : closedPoints V.left →₀ ℤ => d z) (divisorSectionsEquiv_divisorAt hLift b hV.le a)).symm
    _ = divisorSectionsEquiv hLift f (D.obj.map g.op (dv a)) y :=
      (PhilipponEtaleDivisorSections.divisorSectionsEquiv_restrict_closedPoint hLift g (dv a) y hy).symm

end PhilipponEtaleDivisorChartExactness
end


end


