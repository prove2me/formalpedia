-- Prove2me | Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine
-- name    : WeilConjectures_ProjectiveLine
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:41:58.375982+00:00
-- url     : https://prove2.me/theorems/7f82ccca-cd6e-53c7-84ce-53ee95297652
-- title:
--   The projective line over a ring: proper structure map, the two affine charts, their intersection, and base change
-- statement:
--   Let $R$ be a commutative ring and $A$ an $R$-algebra. $\mathbb P^1_R=\operatorname{Proj}R[X_0,X_1]$ (Mathlib), and `P1Over R A` $=\mathbb P^1_R\times_{\operatorname{Spec}R}\operatorname{Spec}A$ (through the isomorphism of $R$ with the degree-$0$ part of the grading, `baseHom`); `P1 A` is the case $R=\mathbb Z$ (as `ULift ℤ`).
--   - The structure map $\pi:\mathbb P^1_A\to\operatorname{Spec}A$ is proper (base change of $\operatorname{Proj}\to\operatorname{Spec}$ of the degree-$0$ part), hence separated, universally closed, locally of finite type and quasi-compact (instances; the degree-$0$ part is of finite type).
--   - The charts $\operatorname{Spec}A[X]\to\mathbb P^1_A$ (`chartι`, `P1.ιU`, `P1.ιV`), given by $D_+(X_i)$, are open immersions; their fibre product is $\operatorname{Spec}A[X,X^{-1}]$ (`interIso`), via $t\mapsto t$ and $s\mapsto t^{-1}$ (`laurentMap`, `chartHom₀₁`, `laurentBase` are the ring maps involved).
--   - Base change: for $A\to A'$, `bcMap` $\mathbb P^1_{A'}\to\mathbb P^1_A$ and `bcIso` $\mathbb P^1_{A'}\cong\mathbb P^1_A\times_A\operatorname{Spec}A'$; for $A\to A/I$ this is the closed fibre `closedFiberIso`, and `bcMap` is a closed immersion for quotients and residue fields (instances). For $R=A$, `isoProj` identifies `P1Over A A` with $\operatorname{Proj}A[X_0,X_1]$.
--
--   **Formalization Note.** The seventeen instances are named after their class and morphism (`isProper_toSpecZero`, `isSeparated_π`, …, `isProper_π_P1`, …, `isClosedImmersion_bcMap_residueField`).
-- source:
--   Auxiliary statement of this formalization (standard algebraic geometry (Proj of a polynomial ring), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b4.hex_a5.Def_WeilConjectures_Etale_ProjLineCharts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The projective line over a ring: proper structure map, the two affine charts, their intersection, and base change -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace WeilConjectures.ProjLine

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

open CommRingCat (ofHom)

section rings

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- The ring map from the degree-`0` part of `R[X₀, X₁]` to `A`. -/
def baseHom : Grading R 0 →+* A :=
  (algebraMap R A).comp (gradeZeroEquiv R).symm.toRingHom

/-- The ring map from the `i`-th chart algebra to `A[X]`. -/
def chartHom (i j : Fin 2) (hij : i ≠ j) : Chart R i →+* Polynomial A :=
  (Polynomial.mapRingHom (algebraMap R A)).comp (chartEquiv R i j hij).toRingHom

/-- The map `R[X, X⁻¹] → A[X, X⁻¹]` induced by `R → A`. -/
def laurentMap : LaurentRing R →+* LaurentRing A :=
  IsLocalization.map (M := Submonoid.powers (Polynomial.X : Polynomial R))
    (T := Submonoid.powers (Polynomial.X : Polynomial A)) (LaurentRing A)
    (Polynomial.mapRingHom (algebraMap R A)) (by
      rw [Submonoid.powers_le]
      exact ⟨1, by simp⟩)

/-- The ring map from the algebra of the intersection of the charts to `A[X, X⁻¹]`. -/
def chartHom₀₁ : Chart₀₁ R →+* LaurentRing A :=
  (laurentMap R A).comp (chartEquiv₀₁ R).toRingHom

/-- The inclusion `A → A[X, X⁻¹]`. -/
abbrev laurentBase : A →+* LaurentRing A :=
  (algebraMap (Polynomial A) (LaurentRing A)).comp Polynomial.C

theorem laurentMap_algebraMap (p : Polynomial R) :
    laurentMap R A (algebraMap _ _ p) =
      algebraMap _ _ (Polynomial.map (algebraMap R A) p) :=
  IsLocalization.map_eq _ _

theorem baseHom_apply (r : R) : baseHom R A (algebraMap R (Grading R 0) r) = algebraMap R A r := by
  simp [baseHom, ← gradeZeroEquiv_apply]

theorem isPushout_poly :
    IsPushout (ofHom (algebraMap R (Polynomial R))) (ofHom (algebraMap R A))
      (ofHom (Polynomial.mapRingHom (algebraMap R A))) (ofHom (Polynomial.C : A →+* Polynomial A)) := by
  let := Polynomial.algebra R A
  exact CommRingCat.isPushout_of_isPushout R (Polynomial R) A (Polynomial A)

theorem isPushout_chart (i j : Fin 2) (hij : i ≠ j) :
    IsPushout (ofHom (algebraMap (Grading R 0) (Chart R i))) (ofHom (baseHom R A))
      (ofHom (chartHom R A i j hij)) (ofHom (Polynomial.C : A →+* Polynomial A)) := by
  refine (isPushout_poly R A).of_iso (gradeZeroEquiv R).toCommRingCatIso
    (chartEquiv R i j hij).symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    apply (chartEquiv R i j hij).injective
    change chartEquiv R i j hij ((chartEquiv R i j hij).symm (Polynomial.C r)) =
      chartEquiv R i j hij (algebraMap (Grading R 0) (Chart R i) (gradeZeroEquiv R r))
    rw [RingEquiv.apply_symm_apply, chartEquiv_algebraMap, RingEquiv.symm_apply_apply]
  · ext r
    simp [baseHom_apply]
  · refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_)
    simp [chartHom]
  · simp

theorem isPushout_laurentPoly :
    IsPushout (ofHom ((algebraMap (Polynomial R) (LaurentRing R)).comp Polynomial.C))
      (ofHom (algebraMap R A)) (ofHom (laurentMap R A)) (ofHom (laurentBase A)) := by
  have hM : (Submonoid.powers (Polynomial.X : Polynomial R)).map
      (Polynomial.mapRingHom (algebraMap R A)) = Submonoid.powers Polynomial.X := by
    rw [Submonoid.map_powers]; simp
  have : IsLocalization ((Submonoid.powers (Polynomial.X : Polynomial R)).map
      (Polynomial.mapRingHom (algebraMap R A))) (LaurentRing A) := by
    rw [hM]; infer_instance
  have t := CommRingCat.isPushout_of_isLocalization (Rₘ := LaurentRing R) (Sₘ := LaurentRing A)
    (Polynomial.mapRingHom (algebraMap R A)) (laurentMap R A)
    (by ext p <;> simp [laurentMap_algebraMap]) (Submonoid.powers Polynomial.X)
  have := (isPushout_poly R A).paste_horiz t.flip
  simpa [← CommRingCat.ofHom_comp] using this

theorem algebraMap_chart₀₁ (x : Grading R 0) :
    algebraMap (Grading R 0) (Chart₀₁ R) x = awayMap₀ (algebraMap (Grading R 0) (Chart R 0) x) := by
  simp only [HomogeneousLocalization.algebraMap_eq, awayMap_fromZeroRingHom]

theorem isPushout_chart₀₁ :
    IsPushout (ofHom (algebraMap (Grading R 0) (Chart₀₁ R))) (ofHom (baseHom R A))
      (ofHom (chartHom₀₁ R A)) (ofHom (laurentBase A)) := by
  refine (isPushout_laurentPoly R A).of_iso (gradeZeroEquiv R).toCommRingCatIso
    (chartEquiv₀₁ R).symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
    apply (chartEquiv₀₁ R).injective
    change chartEquiv₀₁ R ((chartEquiv₀₁ R).symm _) = _
    rw [RingEquiv.apply_symm_apply]
    simp only [RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
      gradeZeroEquiv_apply, algebraMap_chart₀₁, chartEquiv₀₁_awayMap₀]
    rw [chartEquiv_algebraMap, ← gradeZeroEquiv_apply, RingEquiv.symm_apply_apply]
    rfl
  · ext r
    simp [baseHom_apply]
  · refine CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_)
    simp [chartHom₀₁]
  · simp

theorem chartHom₀₁_awayMap₀ (z : Chart R 0) :
    chartHom₀₁ R A (awayMap₀ z) =
      algebraMap (Polynomial A) (LaurentRing A) (chartHom R A 0 1 (by decide) z) := by
  simp [chartHom₀₁, chartHom, chartEquiv₀₁_awayMap₀, laurentMap_algebraMap]

theorem laurentMap_invMap (p : Polynomial R) :
    laurentMap R A (invMap R p) = invMap A (Polynomial.map (algebraMap R A) p) := by
  have : (laurentMap R A).comp (invMap R) =
      (invMap A).comp (Polynomial.mapRingHom (algebraMap R A)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [invMap, laurentMap_algebraMap]
    · simp only [invMap, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.coe_mapRingHom, Polynomial.map_X]
      have h1 := IsLocalization.Away.mul_invSelf (S := LaurentRing R) (Polynomial.X : Polynomial R)
      have h2 := congrArg (laurentMap R A) h1
      rw [map_mul, map_one, laurentMap_algebraMap, Polynomial.map_X] at h2
      calc laurentMap R A (IsLocalization.Away.invSelf Polynomial.X)
          = laurentMap R A (IsLocalization.Away.invSelf Polynomial.X) *
              (algebraMap (Polynomial A) (LaurentRing A) Polynomial.X *
                IsLocalization.Away.invSelf (Polynomial.X : Polynomial A)) := by
            rw [IsLocalization.Away.mul_invSelf, mul_one]
        _ = _ := by rw [← mul_assoc, mul_comm (laurentMap R A _), h2, one_mul]
  exact congrArg (fun f ↦ f p) this

theorem chartHom₀₁_awayMap₁ (z : Chart R 1) :
    chartHom₀₁ R A (awayMap₁ z) = invMap A (chartHom R A 1 0 (by decide) z) := by
  simp [chartHom₀₁, chartHom, chartEquiv₀₁_awayMap₁, laurentMap_invMap]

theorem invMap_C (a : A) : invMap A (Polynomial.C a) = laurentBase A a := by
  simp [invMap]

end rings

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

instance finiteType_gradeZero : Algebra.FiniteType (Grading R 0) (MvPolynomial (Fin 2) R) :=
  haveI : IsScalarTower R (Grading R 0) (MvPolynomial (Fin 2) R) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Grading R 0) (A := MvPolynomial (Fin 2) R)
      fun _ ↦ rfl
  Algebra.FiniteType.of_restrictScalars_finiteType R _ _

/-- The projective line over `A`, as the base change of `Proj R[X₀, X₁]` to `Spec A`. -/
def P1Over : Scheme.{u} :=
  pullback (Proj.toSpecZero (Grading R)) (Spec.map (ofHom (baseHom R A)))

namespace P1Over

/-- The structure morphism `P1Over R A ⟶ Spec A`. -/
def π : P1Over R A ⟶ Spec (.of A) := pullback.snd _ _

/-- The projection `P1Over R A ⟶ Proj R[X₀, X₁]`. -/
def toBase : P1Over R A ⟶ Proj (Grading R) := pullback.fst _ _

theorem toBase_toSpecZero :
    toBase R A ≫ Proj.toSpecZero (Grading R) = π R A ≫ Spec.map (ofHom (baseHom R A)) :=
  pullback.condition

theorem isPullback_toBase :
    IsPullback (toBase R A) (π R A) (Proj.toSpecZero (Grading R)) (Spec.map (ofHom (baseHom R A))) :=
  IsPullback.of_hasPullback _ _

instance isProper_toSpecZero : IsProper (Proj.toSpecZero (Grading R)) := inferInstance

/-- The structure morphism of the projective line is proper. -/
instance isProper_π : IsProper (π R A) :=
  MorphismProperty.pullback_snd _ _ inferInstance

instance isSeparated_π : IsSeparated (π R A) := inferInstance

instance universallyClosed_π : UniversallyClosed (π R A) := inferInstance

instance locallyOfFiniteType_π : LocallyOfFiniteType (π R A) := inferInstance

instance quasiCompact_π : QuasiCompact (π R A) := inferInstance

end P1Over

open P1Over

/-- The open immersion of `D₊(X_i)` into `Proj R[X₀, X₁]`. -/
abbrev awayι (i : Fin 2) : Spec (.of (Chart R i)) ⟶ Proj (Grading R) :=
  Proj.awayι (Grading R) (X i) (X_mem_grading R i) zero_lt_one

theorem awayι_toSpecZero (i : Fin 2) :
    awayι R i ≫ Proj.toSpecZero (Grading R) =
      Spec.map (ofHom (algebraMap (Grading R 0) (Chart R i))) :=
  Proj.awayι_toSpecZero _ _ _ _

theorem SpecMap_comp {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
    (f : B →+* C) (g : C →+* D) :
    Spec.map (ofHom g) ≫ Spec.map (ofHom f) = Spec.map (ofHom (g.comp f)) := by
  rw [← Spec.map_comp]; rfl

/-- The `i`-th affine chart `Spec A[X] ⟶ P1Over R A`. -/
def chartι (i j : Fin 2) (hij : i ≠ j) : Spec (.of (Polynomial A)) ⟶ P1Over R A :=
  pullback.lift (Spec.map (ofHom (chartHom R A i j hij)) ≫ awayι R i)
    (Spec.map (ofHom (Polynomial.C : A →+* Polynomial A))) (by
      rw [Category.assoc, awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp,
        (isPushout_chart R A i j hij).w])

@[reassoc (attr := simp)]
theorem chartι_π (i j : Fin 2) (hij : i ≠ j) :
    chartι R A i j hij ≫ π R A = Spec.map (ofHom (Polynomial.C : A →+* Polynomial A)) :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem chartι_toBase (i j : Fin 2) (hij : i ≠ j) :
    chartι R A i j hij ≫ toBase R A = Spec.map (ofHom (chartHom R A i j hij)) ≫ awayι R i :=
  pullback.lift_fst _ _ _

theorem isPullback_chartι (i j : Fin 2) (hij : i ≠ j) :
    IsPullback (chartι R A i j hij) (Spec.map (ofHom (chartHom R A i j hij))) (toBase R A)
      (awayι R i) := by
  refine IsPullback.of_right ?_ (chartι_toBase R A i j hij) (isPullback_toBase R A).flip
  rw [chartι_π, awayι_toSpecZero]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_chart R A i j hij).flip

instance isOpenImmersion_chartι (i j : Fin 2) (hij : i ≠ j) : IsOpenImmersion (chartι R A i j hij) := by
  rw [← (isPullback_chartι R A i j hij).isoPullback_hom_fst]
  infer_instance

theorem range_chartι (i j : Fin 2) (hij : i ≠ j) :
    Set.range (chartι R A i j hij) =
      toBase R A ⁻¹' (Proj.basicOpen (Grading R) (X i : MvPolynomial (Fin 2) R) : Set _) := by
  have e := (isPullback_chartι R A i j hij).isoPullback_hom_fst
  have hs := (isPullback_chartι R A i j hij).isoPullback.hom.homeomorph.surjective
  rw [← Proj.opensRange_awayι _ _ (X_mem_grading R i) zero_lt_one, Scheme.Hom.coe_opensRange,
    ← Scheme.Pullback.range_fst, ← e]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩

theorem basicOpen_X_sup :
    Proj.basicOpen (Grading R) (X 0 : MvPolynomial (Fin 2) R) ⊔
      Proj.basicOpen (Grading R) (X 1) = ⊤ := by
  have h : ⨆ i : Fin 2, Proj.basicOpen (Grading R) (X i : MvPolynomial (Fin 2) R) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top'
    · exact fun i ↦ ⟨1, X_mem_grading R i⟩
    · suffices h : ∀ p, p ∈ Algebra.adjoin (Grading R 0)
          (Set.range (X : Fin 2 → MvPolynomial (Fin 2) R)) from
        eq_top_iff.mpr fun p _ ↦ h p
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        exact Subalgebra.algebraMap_mem _
          (⟨C a, (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_C _ a)⟩ : Grading R 0)
      | add p q hp hq => exact add_mem hp hq
      | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  rw [← h]
  apply le_antisymm
  · exact sup_le (le_iSup (fun i : Fin 2 ↦ Proj.basicOpen (Grading R) (X i)) 0)
      (le_iSup (fun i : Fin 2 ↦ Proj.basicOpen (Grading R) (X i)) 1)
  · refine iSup_le fun i ↦ ?_
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right

theorem opensRange_chartι_sup :
    (chartι R A 0 1 (by decide)).opensRange ⊔ (chartι R A 1 0 (by decide)).opensRange = ⊤ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_sup, Scheme.Hom.coe_opensRange, range_chartι,
    TopologicalSpace.Opens.coe_top, Set.mem_union, Set.mem_preimage, SetLike.mem_coe,
    Set.mem_univ, iff_true]
  have : toBase R A x ∈ (⊤ : (Proj (Grading R)).Opens) := trivial
  rw [← basicOpen_X_sup R] at this
  exact this

theorem mem_range_chartι (x : P1Over R A) :
    x ∈ Set.range (chartι R A 0 1 (by decide)) ∨ x ∈ Set.range (chartι R A 1 0 (by decide)) := by
  have : x ∈ ((chartι R A 0 1 (by decide)).opensRange ⊔
      (chartι R A 1 0 (by decide)).opensRange : (P1Over R A).Opens) := by
    rw [opensRange_chartι_sup]; trivial
  exact this

theorem isPullback_awayι :
    IsPullback (Spec.map (ofHom (awayMap₀ (R := R)))) (Spec.map (ofHom (awayMap₁ (R := R))))
      (awayι R 0) (awayι R 1) := by
  refine IsPullback.of_iso_pullback ⟨?_⟩
    (Proj.pullbackAwayιIso (Grading R) (X_mem_grading R 0) zero_lt_one (X_mem_grading R 1)
      zero_lt_one rfl).symm ?_ ?_
  · rw [Proj.SpecMap_awayMap_awayι (𝒜 := Grading R) (hx := rfl),
      Proj.SpecMap_awayMap_awayι (𝒜 := Grading R) (hx := mul_comm _ _)]
  · exact Proj.pullbackAwayιIso_inv_fst _ _ _ _ _ rfl
  · exact Proj.pullbackAwayιIso_inv_snd _ _ _ _ _ rfl

theorem isPullback_inter :
    IsPullback (Spec.map (ofHom (algebraMap (Polynomial A) (LaurentRing A))))
      (Spec.map (ofHom (invMap A))) (chartι R A 0 1 (by decide)) (chartι R A 1 0 (by decide)) := by

  have LW : IsPullback (Spec.map (ofHom (chartHom₀₁ R A)))
      (Spec.map (ofHom (algebraMap (Polynomial A) (LaurentRing A))))
      (Spec.map (ofHom (awayMap₀ (R := R)))) (Spec.map (ofHom (chartHom R A 0 1 (by decide)))) := by
    refine IsPullback.of_bot (v₂₁ := Spec.map (ofHom (Polynomial.C : A →+* Polynomial A)))
      (v₂₂ := Spec.map (ofHom (algebraMap (Grading R 0) (Chart R 0))))
      (h₃₁ := Spec.map (ofHom (baseHom R A))) ?_ ?_ ?_
    · rw [SpecMap_comp, SpecMap_comp]
      have h1 : (awayMap₀ (R := R)).comp (algebraMap (Grading R 0) (Chart R 0)) =
          algebraMap (Grading R 0) (Chart₀₁ R) :=
        RingHom.ext fun x ↦ (algebraMap_chart₀₁ R x).symm
      rw [h1]
      exact isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_chart₀₁ R A)
    · rw [SpecMap_comp, SpecMap_comp]
      congr 2
      ext z
      exact chartHom₀₁_awayMap₀ R A z
    · exact isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_chart R A 0 1 (by decide))
  have H1 := LW.paste_horiz (isPullback_awayι R).flip
  have hV : Spec.map (ofHom (chartHom₀₁ R A)) ≫ Spec.map (ofHom (awayMap₁ (R := R))) =
      Spec.map (ofHom (invMap A)) ≫ Spec.map (ofHom (chartHom R A 1 0 (by decide))) := by
    rw [SpecMap_comp, SpecMap_comp]
    congr 2
    ext z
    exact chartHom₀₁_awayMap₁ R A z
  rw [hV, ← chartι_toBase R A 0 1 (by decide)] at H1
  refine (IsPullback.of_right H1 ?_ (isPullback_chartι R A 1 0 (by decide)).flip).flip
  apply pullback.hom_ext
  · change _ ≫ chartι R A 1 0 _ ≫ toBase R A = _ ≫ chartι R A 0 1 _ ≫ toBase R A
    rw [chartι_toBase, chartι_toBase, ← Category.assoc, ← hV, Category.assoc,
      ← (isPullback_awayι R).w, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [SpecMap_comp, SpecMap_comp]
    congr 2
    ext z
    exact chartHom₀₁_awayMap₀ R A z
  · change _ ≫ chartι R A 1 0 _ ≫ π R A = _ ≫ chartι R A 0 1 _ ≫ π R A
    rw [chartι_π, chartι_π, SpecMap_comp, SpecMap_comp]
    congr 2
    ext a
    exact invMap_C A a

/-- The intersection of the two charts is `Spec A[X, X⁻¹]`. -/
def interIso :
    pullback (chartι R A 0 1 (by decide)) (chartι R A 1 0 (by decide)) ≅
      Spec (.of (LaurentRing A)) :=
  (isPullback_inter R A).isoPullback.symm

@[reassoc (attr := simp)]
theorem interIso_hom_algebraMap :
    (interIso R A).hom ≫ Spec.map (ofHom (algebraMap (Polynomial A) (LaurentRing A))) =
      pullback.fst _ _ := by
  simp [interIso]

@[reassoc (attr := simp)]
theorem interIso_hom_invMap :
    (interIso R A).hom ≫ Spec.map (ofHom (invMap A)) = pullback.snd _ _ := by
  simp [interIso]

section baseChange

variable (A' : Type u) [CommRing A'] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']

theorem baseHom_comp : (algebraMap A A').comp (baseHom R A) = baseHom R A' := by
  ext x
  simp [baseHom, ← IsScalarTower.algebraMap_apply]

theorem SpecMap_baseHom_comp :
    Spec.map (ofHom (algebraMap A A')) ≫ Spec.map (ofHom (baseHom R A)) =
      Spec.map (ofHom (baseHom R A')) := by
  rw [SpecMap_comp, baseHom_comp]

/-- The base change morphism `P1Over R A' ⟶ P1Over R A`. -/
def bcMap : P1Over R A' ⟶ P1Over R A :=
  pullback.lift (toBase R A') (π R A' ≫ Spec.map (ofHom (algebraMap A A'))) (by
    rw [toBase_toSpecZero, Category.assoc, SpecMap_baseHom_comp])

@[reassoc (attr := simp)]
theorem bcMap_toBase : bcMap R A A' ≫ toBase R A = toBase R A' := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcMap_π : bcMap R A A' ≫ π R A = π R A' ≫ Spec.map (ofHom (algebraMap A A')) :=
  pullback.lift_snd _ _ _

theorem isPullback_bcMap :
    IsPullback (bcMap R A A') (π R A') (π R A) (Spec.map (ofHom (algebraMap A A'))) := by
  refine IsPullback.of_right ?_ (bcMap_π R A A') (isPullback_toBase R A)
  rw [bcMap_toBase, SpecMap_baseHom_comp]
  exact isPullback_toBase R A'

/-- `P1Over R A' ≅ P1Over R A ×_A Spec A'`. -/
def bcIso : P1Over R A' ≅ pullback (π R A) (Spec.map (ofHom (algebraMap A A'))) :=
  (isPullback_bcMap R A A').isoPullback

@[reassoc (attr := simp)]
theorem bcIso_hom_fst : (bcIso R A A').hom ≫ pullback.fst _ _ = bcMap R A A' :=
  IsPullback.isoPullback_hom_fst _

@[reassoc (attr := simp)]
theorem bcIso_hom_snd : (bcIso R A A').hom ≫ pullback.snd _ _ = π R A' :=
  IsPullback.isoPullback_hom_snd _

theorem isClosedImmersion_bcMap (h : Function.Surjective (algebraMap A A')) :
    IsClosedImmersion (bcMap R A A') := by
  have : IsClosedImmersion (Spec.map (ofHom (algebraMap A A'))) :=
    IsClosedImmersion.spec_of_surjective _ h
  rw [← (isPullback_bcMap R A A').isoPullback_hom_fst]
  infer_instance

end baseChange

/-- For `R = A`, `Spec` of `baseHom` is an isomorphism. -/
instance isIso_SpecMap_baseHom (A : Type u) [CommRing A] : IsIso (Spec.map (ofHom (baseHom A A))) := by
  have hb : Function.Bijective (baseHom A A) := by
    simpa [baseHom] using (gradeZeroEquiv A).symm.bijective
  have : IsIso (ofHom (baseHom A A)) :=
    (RingEquiv.ofBijective (baseHom A A) hb).toCommRingCatIso.isIso_hom
  infer_instance

/-- For `R = A`, `P1Over A A ≅ Proj A[X₀, X₁]`. -/
def isoProj (A : Type u) [CommRing A] : P1Over A A ≅ Proj (Grading A) :=
  haveI : IsIso (toBase A A) := (isPullback_toBase A A).isIso_fst_of_isIso (isIso_SpecMap_baseHom A)
  asIso (toBase A A)

@[simp] theorem isoProj_hom (A : Type u) [CommRing A] : (isoProj A).hom = toBase A A := rfl

section P1

attribute [local instance] ULift.algebra'

variable (A : Type u) [CommRing A]

/-- The projective line over `A` (base ring `ℤ`). -/
abbrev P1 : Scheme.{u} := P1Over (ULift.{u} ℤ) A

namespace P1

/-- The structure morphism `P1 A ⟶ Spec A`. -/
abbrev π : P1 A ⟶ Spec (.of A) := P1Over.π (ULift.{u} ℤ) A

instance isProper_π_P1 : IsProper (π A) := P1Over.isProper_π _ _
instance isSeparated_π_P1 : IsSeparated (π A) := inferInstance
instance universallyClosed_π_P1 : UniversallyClosed (π A) := inferInstance
instance locallyOfFiniteType_π_P1 : LocallyOfFiniteType (π A) := inferInstance
instance quasiCompact_π_P1 : QuasiCompact (π A) := inferInstance

/-- The chart `Spec A[X] ⟶ P1 A` where `X₀` is invertible. -/
abbrev ιU : Spec (.of (Polynomial A)) ⟶ P1 A := chartι (ULift.{u} ℤ) A 0 1 (by decide)

/-- The chart `Spec A[X] ⟶ P1 A` where `X₁` is invertible. -/
abbrev ιV : Spec (.of (Polynomial A)) ⟶ P1 A := chartι (ULift.{u} ℤ) A 1 0 (by decide)

instance isOpenImmersion_ιU : IsOpenImmersion (ιU A) := inferInstance
instance isOpenImmersion_ιV : IsOpenImmersion (ιV A) := inferInstance

theorem ιU_π : ιU A ≫ π A = Spec.map (ofHom (Polynomial.C : A →+* Polynomial A)) :=
  chartι_π _ _ _ _ _

theorem ιV_π : ιV A ≫ π A = Spec.map (ofHom (Polynomial.C : A →+* Polynomial A)) :=
  chartι_π _ _ _ _ _

theorem opensRange_sup : (ιU A).opensRange ⊔ (ιV A).opensRange = ⊤ :=
  opensRange_chartι_sup _ _

theorem mem_range (x : P1 A) : x ∈ Set.range (ιU A) ∨ x ∈ Set.range (ιV A) :=
  mem_range_chartι _ _ x

theorem isPullback_inter :
    IsPullback (Spec.map (ofHom (algebraMap (Polynomial A) (LaurentRing A))))
      (Spec.map (ofHom (invMap A))) (ιU A) (ιV A) :=
  ProjLine.isPullback_inter _ _

/-- The intersection of the two charts of `P1 A` is `Spec A[X, X⁻¹]`. -/
def interIso : pullback (ιU A) (ιV A) ≅ Spec (.of (LaurentRing A)) :=
  ProjLine.interIso _ _

section baseChange

variable (A' : Type u) [CommRing A'] [Algebra A A']

instance isScalarTower_uliftInt : IsScalarTower (ULift.{u} ℤ) A A' :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by simp

/-- The base change morphism `P1 A' ⟶ P1 A`. -/
abbrev bcMap : P1 A' ⟶ P1 A := ProjLine.bcMap (ULift.{u} ℤ) A A'

theorem bcMap_π : bcMap A A' ≫ π A = π A' ≫ Spec.map (ofHom (algebraMap A A')) :=
  ProjLine.bcMap_π _ _ _

theorem isPullback_bcMap :
    IsPullback (bcMap A A') (π A') (π A) (Spec.map (ofHom (algebraMap A A'))) :=
  ProjLine.isPullback_bcMap _ _ _

/-- `P1 A' ≅ P1 A ×_A Spec A'`. -/
def bcIso : P1 A' ≅ pullback (π A) (Spec.map (ofHom (algebraMap A A'))) :=
  ProjLine.bcIso _ _ _

theorem bcIso_hom_fst : (bcIso A A').hom ≫ pullback.fst _ _ = bcMap A A' :=
  ProjLine.bcIso_hom_fst _ _ _

theorem isClosedImmersion_bcMap (h : Function.Surjective (algebraMap A A')) :
    IsClosedImmersion (bcMap A A') :=
  ProjLine.isClosedImmersion_bcMap _ _ _ h

end baseChange

/-- `P1 (A ⧸ I) ≅ P1 A ×_A Spec (A ⧸ I)`. -/
def closedFiberIso (I : Ideal A) :
    P1 (A ⧸ I) ≅ pullback (π A) (Spec.map (ofHom (Ideal.Quotient.mk I))) :=
  bcIso A (A ⧸ I)

instance isClosedImmersion_bcMap_quotient (I : Ideal A) : IsClosedImmersion (bcMap A (A ⧸ I)) :=
  isClosedImmersion_bcMap A (A ⧸ I) Ideal.Quotient.mk_surjective

instance isClosedImmersion_bcMap_residueField [IsLocalRing A] : IsClosedImmersion (bcMap A (IsLocalRing.ResidueField A)) :=
  isClosedImmersion_bcMap A _ IsLocalRing.residue_surjective

end P1

end P1

end WeilConjectures.ProjLine


