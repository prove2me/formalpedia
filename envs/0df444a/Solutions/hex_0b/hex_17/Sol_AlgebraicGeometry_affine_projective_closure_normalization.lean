-- Prove2me | solution 1 for AlgebraicGeometry.affine_projective_closure_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:48.534198+00:00
-- url     : https://prove2.me/submissions/6d3f23cc-d70e-4324-a2f3-ade4484828ac

import Mathlib
import Theorems.hex_f2.hex_c4.Thm_AlgebraicGeometry_exists_affine_projective_compactification
import Theorems.hex_9a.hex_74.Thm_IsIntegralClosure_finite_of_finiteType

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.affine_projective_closure_normalization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

private lemma generic_sections_algEquiv (Z : Scheme.{u}) [IsIntegral Z] (U : Z.Opens)
    [Nonempty U] :
    letI := ((Z.fromSpecStalk (genericPoint Z)).app U).hom.toAlgebra
    Nonempty (Z.functionField ≃ₐ[Γ(Z, U)]
      Γ(Spec Z.functionField, (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U)) := by
  let := ((Z.fromSpecStalk (genericPoint Z)).app U).hom.toAlgebra
  have hx : genericPoint Z ∈ U :=
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hV : (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U = ⊤ := by
    refine eq_top_iff.mpr fun p _ ↦ ?_
    have hp : Z.fromSpecStalk (genericPoint Z) p ⤳ genericPoint Z := by
      have hr : Z.fromSpecStalk (genericPoint Z) p ∈
          Set.range (Z.fromSpecStalk (genericPoint Z)) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at hr
    exact hp.mem_open U.isOpen hx
  have hiso : IsIso ((Spec Z.functionField).presheaf.map
      (homOfLE (le_top : (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U ≤ ⊤)).op) := by
    rw [Subsingleton.elim (homOfLE (le_top : (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U ≤ ⊤))
      (eqToHom hV)]
    infer_instance
  let g := (Scheme.ΓSpecIso Z.functionField).inv ≫ (Spec Z.functionField).presheaf.map
      (homOfLE (le_top : (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U ≤ ⊤)).op
  refine ⟨AlgEquiv.ofRingEquiv (f := (asIso g).commRingCatIsoToRingEquiv) fun a ↦ ?_⟩
  change g ((Z.germToFunctionField U) a) = ((Z.fromSpecStalk (genericPoint Z)).app U) a
  rw [Scheme.fromSpecStalk_app hx]
  rfl

private lemma generic_integralClosure_finite (k : Type u) [Field k] (Z : Scheme.{u})
    [IsIntegral Z] (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (U : Z.Opens)
    (hU : IsAffineOpen U) [Nonempty U] :
    letI := ((Z.fromSpecStalk (genericPoint Z)).app U).hom.toAlgebra
    Module.Finite Γ(Z, U) (integralClosure Γ(Z, U)
      Γ(Spec Z.functionField, (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U)) := by
  let := ((Z.fromSpecStalk (genericPoint Z)).app U).hom.toAlgebra
  obtain ⟨e⟩ := generic_sections_algEquiv Z U
  have := functionField_isFractionRing_of_isAffineOpen Z U hU
  let φ : CommRingCat.of k ⟶ Γ(Z, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U (by simp)
  let : Algebra k Γ(Z, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType k Γ(Z, U) := by
    change φ.hom.FiniteType
    simp only [φ, CommRingCat.hom_comp]
    exact RingHom.FiniteType.comp (s.finiteType_appLE (isAffineOpen_top _) hU _)
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  have : Module.Finite Γ(Z, U) (integralClosure Γ(Z, U) Z.functionField) :=
    IsIntegralClosure.finite_of_finiteType k Γ(Z, U) Z.functionField Z.functionField
      (integralClosure Γ(Z, U) Z.functionField)
  exact Module.Finite.equiv ((e.subalgebraMap _).trans
    (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv e))).toLinearEquiv

private lemma generic_integralClosure_normal (Z : Scheme.{u}) [IsIntegral Z] (U : Z.Opens)
    (hU : IsAffineOpen U) [Nonempty U] :
    letI := ((Z.fromSpecStalk (genericPoint Z)).app U).hom.toAlgebra
    IsDomain (integralClosure Γ(Z, U)
      Γ(Spec Z.functionField, (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U)) ∧
    IsIntegrallyClosed (integralClosure Γ(Z, U)
      Γ(Spec Z.functionField, (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U)) := by
  let := ((Z.fromSpecStalk (genericPoint Z)).app U).hom.toAlgebra
  obtain ⟨e⟩ := generic_sections_algEquiv Z U
  have := functionField_isFractionRing_of_isAffineOpen Z U hU
  let eC : integralClosure Γ(Z, U) Z.functionField ≃ₐ[Γ(Z, U)] integralClosure Γ(Z, U)
      Γ(Spec Z.functionField, (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U) :=
    (e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv e))
  have : IsIntegrallyClosed (integralClosure Γ(Z, U) Z.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension Z.functionField
  exact ⟨Function.Injective.isDomain eC.symm.toRingEquiv.toRingHom eC.symm.injective,
    IsIntegrallyClosed.of_equiv eC.toRingEquiv⟩

private lemma spec_stalk_isIntegrallyClosed (R : CommRingCat.{u}) [IsDomain R]
    [IsIntegrallyClosed R] (p : Spec R) :
    IsIntegrallyClosed ((Spec R).presheaf.stalk p) := by
  let : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  exact isIntegrallyClosed_of_isLocalization _ p.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors _)

set_option backward.isDefEq.respectTransparency false in

private theorem generic_normalization_finite_over_field
    (k : Type u) [hk : Field k] (Z : Scheme.{u}) [hZint : IsIntegral Z]
    [QuasiSeparatedSpace Z] (s : Z ⟶ Spec (.of k))
    [hs : LocallyOfFiniteType s] :
    IsFinite (Z.fromSpecStalk (genericPoint Z)).fromNormalization := by
  have hcov : (⨆ V : {V : Z.affineOpens // Nonempty (V : Z.Opens)}, (V.1 : Z.Opens)) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨⟨x, hxV⟩⟩⟩, hxV⟩
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _ hcov]
  rintro ⟨U, hne⟩
  let e := IsOpenImmersion.isoOfRangeEq
    ((Z.fromSpecStalk (genericPoint Z)).fromNormalization ⁻¹ᵁ U).ι
    ((Z.fromSpecStalk (genericPoint Z)).normalizationOpenCover.f U)
      (by simpa using
        congr($((Z.fromSpecStalk (genericPoint Z)).fromNormalization_preimage U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ U.2.isoSpec.hom]
  have : ((Z.fromSpecStalk (genericPoint Z)).normalizationDiagramMap.app (.op U)).hom.Finite := by
    let := ((Z.fromSpecStalk (genericPoint Z)).app U).hom.toAlgebra
    change (algebraMap Γ(Z, U) (integralClosure Γ(Z, U)
      Γ(Spec Z.functionField, (Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U))).Finite
    exact RingHom.finite_algebraMap.mpr (generic_integralClosure_finite k Z s U U.2)
  convert! (IsFinite.SpecMap_iff _).mpr this
  rw [← cancel_mono U.2.fromSpec]
  simp [IsAffineOpen.isoSpec_hom, e, Scheme.Hom.ι_fromNormalization]

private theorem generic_normalization_stalks_normal
    (Z : Scheme.{u}) [hZint : IsIntegral Z] [QuasiSeparatedSpace Z] :
    ∀ x : (Z.fromSpecStalk (genericPoint Z)).normalization,
      IsIntegrallyClosed
        (((Z.fromSpecStalk (genericPoint Z)).normalization).presheaf.stalk x) := by
  intro x
  let f := Z.fromSpecStalk (genericPoint Z)
  obtain ⟨y, hy⟩ := f.normalizationOpenCover.covers x
  let U := f.normalizationOpenCover.idx x
  have : Nonempty U.1 := ⟨⟨_, U.2.range_fromSpec.subset
    (Set.mem_range_self (Spec.map (f.normalizationDiagramMap.app (.op U.1)) y))⟩⟩
  obtain ⟨hdom, hnorm⟩ := generic_integralClosure_normal Z U.1 U.2
  have hst : IsIntegrallyClosed ((Spec (f.normalizationDiagram.obj (.op U.1))).presheaf.stalk y) :=
    @spec_stalk_isIntegrallyClosed _ hdom hnorm y
  rw [← hy]
  exact @IsIntegrallyClosed.of_equiv _ _ _ _
    (asIso ((f.normalizationOpenCover.f U).stalkMap y)).commRingCatIsoToRingEquiv.symm hst

private theorem generic_normalization_dominant
    (Z : Scheme.{u}) [hZint : IsIntegral Z] [QuasiSeparatedSpace Z] :
    IsDominant (Z.fromSpecStalk (genericPoint Z)).fromNormalization := by
  let η := Z.fromSpecStalk (genericPoint Z)
  have hη : IsDominant η := by
    refine ⟨dense_iff_closure_eq.mpr ?_⟩
    have hmem : genericPoint Z ∈ Set.range η :=
      ⟨IsLocalRing.closedPoint (Z.presheaf.stalk (genericPoint Z)),
        Scheme.fromSpecStalk_closedPoint⟩
    apply Set.Subset.antisymm (Set.subset_univ _)
    have hsub : ({genericPoint Z} : Set Z) ⊆ Set.range η := Set.singleton_subset_iff.mpr hmem
    simpa only [genericPoint_closure] using closure_mono hsub
  let instComp : IsDominant (η.toNormalization ≫ η.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    exact hη
  exact IsDominant.of_comp η.toNormalization η.fromNormalization

/-- The normalization of the projective closure of an affine variety -/
theorem _root_.solution
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [hXint : IsIntegral X] [hXaffine : IsAffine X]
    [hf : LocallyOfFiniteType f] :
    ∃ (n : ℕ)
      (chart : 𝔸(ULift.{u} (Fin n); Spec (.of k)) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
      (e : X ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)))
      (hZint : IsIntegral (e ≫ chart).image)
      (hZqs : QuasiSeparatedSpace (e ≫ chart).image),
      letI instZint : IsIntegral (e ≫ chart).image := hZint
      letI instZqs : QuasiSeparatedSpace (e ≫ chart).image := hZqs
      let Z := (e ≫ chart).image
      let η := Z.fromSpecStalk (genericPoint Z)
      IsOpenImmersion chart ∧
      Set.range chart =
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
          (MvPolynomial.X (Fin.last n)) : Set
            (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))) ∧
      chart ≫ ProjSpace.π k n = (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) ∧
      IsClosedImmersion e ∧
      e ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = f ∧
      IsOpenImmersion (e ≫ chart).toImage ∧
      IsClosedImmersion (e ≫ chart).imageι ∧
      Set.range (e ≫ chart).imageι = closure (Set.range (e ≫ chart)) ∧
      IsFinite η.fromNormalization ∧ IsDominant η.fromNormalization ∧
      Surjective η.fromNormalization ∧ IsIntegral η.normalization ∧
      (∀ x : η.normalization, IsIntegrallyClosed (η.normalization.presheaf.stalk x)) ∧
      IsProper (η.fromNormalization ≫ (e ≫ chart).imageι ≫ ProjSpace.π k n) := by
  obtain ⟨n, chart, e, hchart, hchartRange, hchartOver, he, heOver,
    hOpen, hZint, hclosed, hclosure⟩ := exists_affine_projective_compactification k X f
  let Z := (e ≫ chart).image
  let instZint : IsIntegral Z := hZint
  let instZclosed : IsClosedImmersion (e ≫ chart).imageι := hclosed
  let instZproper : IsProper ((e ≫ chart).imageι ≫ ProjSpace.π k n) := inferInstance
  let instZqs : QuasiSeparatedSpace Z :=
    quasiSeparatedSpace_of_quasiSeparated ((e ≫ chart).imageι ≫ ProjSpace.π k n)
  let η := Z.fromSpecStalk (genericPoint Z)
  let instFinite : IsFinite η.fromNormalization :=
    generic_normalization_finite_over_field k Z ((e ≫ chart).imageι ≫ ProjSpace.π k n)
  let instDominant : IsDominant η.fromNormalization := generic_normalization_dominant Z
  have hsurj : Surjective η.fromNormalization := inferInstance
  have hnormInt : IsIntegral η.normalization := inferInstance
  have hnorm : ∀ x : η.normalization,
      IsIntegrallyClosed (η.normalization.presheaf.stalk x) := generic_normalization_stalks_normal Z
  have hproper : IsProper (η.fromNormalization ≫ (e ≫ chart).imageι ≫ ProjSpace.π k n) :=
    inferInstance
  exact ⟨n, chart, e, hZint, instZqs, hchart, hchartRange, hchartOver, he, heOver,
    hOpen, hclosed, hclosure, instFinite, instDominant, hsurj, hnormInt, hnorm, hproper⟩

end AlgebraicGeometry
end

end
