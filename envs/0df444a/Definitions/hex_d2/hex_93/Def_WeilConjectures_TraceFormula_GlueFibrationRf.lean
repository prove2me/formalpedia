-- Prove2me | Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
-- name    : WeilConjectures_TraceFormula_GlueFibrationRf
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:54:37.0369+00:00
-- url     : https://prove2.me/theorems/d2933a33-987e-51be-a7a7-421ac551dec5
-- title:
--   Comparable compactly supported cohomology and open base change
-- statement:
--   Here `Sheaves Y n` is the category of étale sheaves of $\mathbb Z/n$-modules on $Y$. - `CompactComparable`: two compactifications have isomorphic compactly supported cohomology compatibly with Frobenius.
--   - `coefPushIdIso`, `coefPullIdIso`, `mapPlusIsoOfIsoId`: pushforward and pullback along the identity.
--   - Base change of `RfShriekΛ` along open immersions (`pullbackPlus_rightDerived_open_iso`, `pullbackPlus_open_RfShriekΛ_iso`), and closed embeddings into projective space on charts.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a9.hex_9c.Def_WeilConjectures_Etale_ProperBaseChangeOSh
import Definitions.hex_45.hex_20.Def_WeilConjectures_Etale_RfShriekAbsolute
import Definitions.hex_51.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseFrobScalar
import Definitions.hex_7f.hex_af.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanish

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparable compactly supported cohomology and open base change -/

noncomputable section
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

section Comparable

variable {X U X' U' : Scheme.{0}}

/-- Two compactifications have isomorphic compactly supported cohomology, compatibly with Frobenius. -/
def CompactComparable (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
    (K : DerivedCategory.Plus (Sheaves U n)) (c' : X' ⟶ Spec (.of κ)) (jX' : U' ⟶ X')
    [IsOpenImmersion jX'] (K' : DerivedCategory.Plus (Sheaves U' n)) : Prop :=
  ∃ e : compactSections n c jX K ≅ compactSections n c' jX' K',
    ∀ r, compactFrobenius n p c jX K r ≫ e.hom = e.hom ≫ compactFrobenius n p c' jX' K' r

variable {n p}

variable (n p)

end Comparable

omit [NeZero n] in

/-- Pushforward of `ℤ/n`-sheaves along the identity is the identity. -/
def coefPushIdIso (U : Scheme.{0}) : CoefficientFibre.coefficientPushforward n (𝟙 U) ≅ 𝟭 (Sheaves U n) :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor U n)).whiskeringRight
    (Sheaves U n)).preimageIso
    (CoefficientFibre.coefficientPushforwardForgetIso n (𝟙 U) ≪≫
      Functor.isoWhiskerLeft (forgetFunctor U n) (smallEtalePushforwardId U) ≪≫
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

omit [NeZero n] in

/-- A functor isomorphic to the identity acts as the identity on bounded-below complexes. -/
def mapPlusIsoOfIsoId {U : Scheme.{0}} (F : Sheaves U n ⥤ Sheaves U n) [F.Additive]
    (α : F ≅ 𝟭 _) (G : CochainComplex (Sheaves U n) ℤ) (m : ℤ) [G.IsStrictlyGE m] :
    (F.mapCochainComplexPlus).obj ⟨G, m, inferInstance⟩ ≅ ⟨G, m, inferInstance⟩ :=
  (CochainComplex.Plus.fullyFaithfulι _).preimageIso
    ((NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).app G ≪≫
      (Functor.mapHomologicalComplexIdIso (Sheaves U n) (ComplexShape.up ℤ)).app G)

omit [NeZero n] in

/-- Pullback of `ℤ/n`-sheaves along the identity is the identity. -/
def coefPullIdIso (U : Scheme.{0}) : coefficientPullback n (𝟙 U) ≅ 𝟭 (Sheaves U n) :=
  ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor U n)).whiskeringRight
    (Sheaves U n)).preimageIso
    (coefficientPullbackForgetIso n (𝟙 U) ≪≫
      Functor.isoWhiskerLeft (forgetFunctor U n) (smallEtalePullbackId U) ≪≫
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

omit [NeZero n] in

theorem pullbackPlusIdIso (U : Scheme.{0}) (K : DerivedCategory.Plus (Sheaves U n)) :
    Nonempty ((pullbackPlus n (𝟙 U)).obj K ≅ K) := by
  obtain ⟨m, hm⟩ := K.2
  have : K.obj.IsGE m := hm
  obtain ⟨G, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K.obj m
  let eK : plusOf n G m ≅ K := DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.quotientCompQhIso (Sheaves U n)).app G ≪≫ e.symm)
  let a : (pullbackPlus n (𝟙 U)).obj (plusOf n G m) ≅ plusOf n G m :=
    exactDerivedPlusOnComplexIso (coefficientPullback n (𝟙 U)) ⟨G, m, inferInstance⟩ ≪≫
      DerivedCategory.Plus.Q.mapIso (mapPlusIsoOfIsoId n _ (coefPullIdIso n U) G m)
  exact ⟨(pullbackPlus n (𝟙 U)).mapIso eK.symm ≪≫ a ≪≫ eK⟩

theorem pullbackPlus_rightDerived_open_iso {P' X V Y : Scheme.{0}} (jP : P' ⟶ X)
    [IsOpenImmersion jP] (fbar' : P' ⟶ V) (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV]
    (hpb : IsPullback jP fbar' g jV) (M : DerivedCategory.Plus (Sheaves X n)) :
    Nonempty ((pullbackPlus n jV).obj
        ((CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj M) ≅
      (CoefficientFibre.coefficientPushforward n fbar').rightDerivedFunctorPlus.obj
        ((pullbackPlus n jP).obj M)) := by
  let A := CoefficientFibre.coefficientPushforward n g
  let B := coefficientPullback n jV
  let C := coefficientPullback n jP
  let D := CoefficientFibre.coefficientPushforward n fbar'
  let ab : smallEtalePushforward g ⋙ smallEtalePullback jV ≅
      smallEtalePullback jP ⋙ smallEtalePushforward fbar' :=
    Functor.isoWhiskerLeft (smallEtalePushforward g) (restrIsoPullback jV).symm ≪≫
      ParallelComponents.Pasting.restrCartesianPushforwardIso jV g fbar' jP hpb.flip ≪≫
      Functor.isoWhiskerRight (restrIsoPullback jP) (smallEtalePushforward fbar')
  let β : A ⋙ B ≅ C ⋙ D :=
    ((Functor.FullyFaithful.ofFullyFaithful (forgetFunctor V n)).whiskeringRight
      (Sheaves X n)).preimageIso
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft A (coefficientPullbackForgetIso n jV) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (CoefficientFibre.coefficientPushforwardForgetIso n g) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (forgetFunctor X n) ab ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (coefficientPullbackForgetIso n jP).symm _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft C (CoefficientFibre.coefficientPushforwardForgetIso n fbar').symm ≪≫
        (Functor.associator _ _ _).symm)
  let adj : nativeShriek jP n ⊣ C :=
    ((shriekAdj jP).ofNatIsoRight (restrIsoPullback jP)).restrictFullyFaithful
      (Functor.FullyFaithful.ofFullyFaithful (forgetFunctor P' n))
      (Functor.FullyFaithful.ofFullyFaithful (forgetFunctor X n))
      (nativeShriekForgetIso jP n).symm (coefficientPullbackForgetIso n jP).symm
  have hC : ∀ I : Sheaves X n, Injective I → Injective (C.obj I) :=
    fun I _ ↦ Injective.injective_of_adjoint adj I
  let e1 : DerivedCategory.Plus.ι.obj ((pullbackPlus n jV).obj (A.rightDerivedFunctorPlus.obj M)) ≅
      DerivedCategory.Plus.ι.obj ((A ⋙ B).rightDerivedFunctorPlus.obj M) :=
    (exactDerivedPlusFactors B).app _ ≪≫
      (rightDerivedPlusCompExactIso n A B (A ⋙ B) (Iso.refl _) M).symm
  let e2 := TraceFormula.Additivity.rightDerivedCompIso' C D (A ⋙ B) β.symm hC M
  let e3 : DerivedCategory.Plus.ι.obj (C.rightDerivedFunctorPlus.obj M) ≅
      DerivedCategory.Plus.ι.obj ((pullbackPlus n jP).obj M) :=
    rightDerivedPlusIsoOfExact n C M ≪≫ ((exactDerivedPlusFactors C).app M).symm
  exact ⟨DerivedCategory.Plus.ι.preimageIso e1 ≪≫ e2.symm ≪≫
    D.rightDerivedFunctorPlus.mapIso (DerivedCategory.Plus.ι.preimageIso e3)⟩

theorem pullbackPlus_open_RfShriekΛ_iso {U P' X V Y : Scheme.{0}} (jP : P' ⟶ X)
    [IsOpenImmersion jP] (fbar' : P' ⟶ V) (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV]
    (hpb : IsPullback jP fbar' g jV) (j' : U ⟶ P') [IsOpenImmersion j']
    (K : DerivedCategory.Plus (Sheaves U n)) :
    Nonempty ((pullbackPlus n jV).obj ((RfShriekΛ n (j' ≫ jP) g).obj K) ≅
      (RfShriekΛ n j' fbar').obj K) := by
  obtain ⟨a⟩ := pullbackPlus_rightDerived_open_iso n jP fbar' g jV hpb
    ((nativeDerivedShriekPlus (j' ≫ jP) n).obj K)
  have H : IsPullback (𝟙 U) j' (j' ≫ jP) jP := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  let b := (nativeShriekPullbackPlusIso n (j' ≫ jP) jP (𝟙 U) j' H).app K
  obtain ⟨c⟩ := pullbackPlusIdIso n U K
  exact ⟨a ≪≫ (CoefficientFibre.coefficientPushforward n fbar').rightDerivedFunctorPlus.mapIso
    (b ≪≫ (nativeDerivedShriekPlus j' n).mapIso c)⟩

theorem exists_closed_PN_of_chart {P V : Scheme.{0}} (p : P ⟶ V) {B : Type} [CommRing B]
    (y : Spec (.of B) ⟶ V) {A : Type} [CommRing A] (u : Spec (.of A) ⟶ V) [IsOpenImmersion u]
    (N : ℕ) (jP : pullback u p ⟶ TraceFormula.Additivity.PN A N) [IsClosedImmersion jP]
    (hj : jP ≫ TraceFormula.Additivity.PN.toSpec A N = pullback.fst u p) (hr : Set.range y ⊆ Set.range u) :
    ∃ m : pullback y p ⟶ TraceFormula.Additivity.PN B N, IsClosedImmersion m ∧
      m ≫ TraceFormula.Additivity.PN.toSpec B N = pullback.fst y p := by
  let y' := IsOpenImmersion.lift u y hr
  have hy' : y' ≫ u = y := IsOpenImmersion.lift_fac _ _ _
  let ψ := Spec.preimage y'
  let _ : Algebra A B := ψ.hom.toAlgebra
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap A B)) = y' := by
    change Spec.map (CommRingCat.ofHom ψ.hom) = y'
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hjπ : jP ≫ ProjSpace.π A N = pullback.fst u p := by
    rw [← TraceFormula.Additivity.PN.toSpec_eq_π]
    exact hj
  let q : pullback y p ⟶ pullback u p :=
    pullback.lift (pullback.fst y p ≫ y') (pullback.snd y p) (by
      rw [Category.assoc, hy']
      exact pullback.condition)
  have hq1 : q ≫ pullback.fst u p = pullback.fst y p ≫ y' := pullback.lift_fst _ _ _
  have hq2 : q ≫ pullback.snd u p = pullback.snd y p := pullback.lift_snd _ _ _
  have hPA : IsPullback q (pullback.fst y p) (pullback.fst u p) y' := by
    refine IsPullback.of_right ?_ hq1 (IsPullback.of_hasPullback u p).flip
    rw [hq2, hy']
    exact (IsPullback.of_hasPullback y p).flip
  have hPN := ProjSpace.isPullback_map A B N
  rw [hψ] at hPN
  let m : pullback y p ⟶ TraceFormula.Additivity.PN B N :=
    hPN.lift (q ≫ jP) (pullback.fst y p) (by rw [Category.assoc, hjπ, hq1])
  have hm1 : m ≫ ProjSpace.map A B N = q ≫ jP := hPN.lift_fst _ _ _
  have hm2 : m ≫ ProjSpace.π B N = pullback.fst y p := hPN.lift_snd _ _ _
  have hsq : IsPullback q m jP (ProjSpace.map A B N) := by
    refine IsPullback.of_bot ?_ hm1.symm hPN
    rw [hm2, hjπ]
    exact hPA
  refine ⟨m, MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq inferInstance, ?_⟩
  rw [TraceFormula.Additivity.PN.toSpec_eq_π]
  exact hm2

theorem locallyProjective_comp_closed {k : Type} [Field k] {X'' X' X : Scheme.{0}}
    (z : X'' ⟶ X') [IsClosedImmersion z] {p : X' ⟶ X} (hp : TraceFormula.Additivity.LocallyProjective k p) :
    TraceFormula.Additivity.LocallyProjective k (z ≫ p) := by
  intro x
  obtain ⟨A, _, _, hft, u, _, N, jP, _, hx, hj⟩ := hp x
  let m : pullback u (z ≫ p) ⟶ pullback u p :=
    pullback.lift (pullback.fst u (z ≫ p)) (pullback.snd u (z ≫ p) ≫ z) (by
      rw [pullback.condition, Category.assoc])
  have hm1 : m ≫ pullback.fst u p = pullback.fst u (z ≫ p) := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd u p = pullback.snd u (z ≫ p) ≫ z := pullback.lift_snd _ _ _
  have hsq : IsPullback m (pullback.snd u (z ≫ p)) (pullback.snd u p) z := by
    refine IsPullback.of_right ?_ hm2 (IsPullback.of_hasPullback u p).flip.flip
    rw [hm1]
    exact (IsPullback.of_hasPullback u (z ≫ p))
  have : IsClosedImmersion m :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip inferInstance
  refine ⟨A, _, _, hft, u, inferInstance, N, m ≫ jP, inferInstance, hx, ?_⟩
  rw [Category.assoc, hj, hm1]

theorem locallyProjective_pullback_fst {k : Type} [Field k] {P P' V : Scheme.{0}} (fbar : P ⟶ V)
    (fbar' : P' ⟶ V) (w : V ⟶ Spec (.of k)) [LocallyOfFiniteType (fbar ≫ w)]
    (hp' : TraceFormula.Additivity.LocallyProjective k fbar') :
    TraceFormula.Additivity.LocallyProjective k (pullback.fst fbar fbar') := by
  intro x
  obtain ⟨A, _, _, _, u, _, N, jP, _, ⟨a, ha⟩, hj⟩ := hp' (fbar x)
  have hW : IsOpen (⇑fbar ⁻¹' Set.range ⇑u) := u.isOpenEmbedding.isOpen_range.preimage fbar.continuous
  obtain ⟨_, ⟨V', hV', rfl⟩, hxV, hsub⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ⇑fbar ⁻¹' Set.range ⇑u from ⟨a, ha⟩) hW
  let B : Type := Γ(P, V')
  let uB : Spec (.of B) ⟶ P := hV'.fromSpec
  let h : Spec (.of B) ⟶ Spec (.of k) := uB ≫ fbar ≫ w
  let φ := Spec.preimage h
  let _ : Algebra k B := φ.hom.toAlgebra
  have hspec : Spec.map (CommRingCat.ofHom (algebraMap k B)) = h := by
    change Spec.map (CommRingCat.ofHom φ.hom) = h
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hft : Algebra.FiniteType k B := by
    have : LocallyOfFiniteType h := inferInstance
    rw [← hspec, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
    exact RingHom.finiteType_algebraMap.mp this
  have hr : Set.range ⇑(uB ≫ fbar) ⊆ Set.range ⇑u := by
    rintro _ ⟨z, rfl⟩
    have hz : uB z ∈ (V' : Set P) := by
      rw [← hV'.range_fromSpec]
      exact ⟨z, rfl⟩
    exact hsub hz
  obtain ⟨m, hm, hm2⟩ := exists_closed_PN_of_chart fbar' (uB ≫ fbar) u N jP hj hr
  refine ⟨B, _, _, hft, uB, inferInstance, N,
    (pullbackRightPullbackFstIso fbar fbar' uB).hom ≫ m, inferInstance, ?_, ?_⟩
  · rw [hV'.range_fromSpec]
    exact hxV
  · rw [Category.assoc, hm2, pullbackRightPullbackFstIso_hom_fst]

theorem isPullback_toImage_of_section {U T P : Scheme.{0}} (f : U ⟶ T) [IsImmersion f]
    [QuasiCompact f] (q : T ⟶ P) [IsSeparated q] (j : U ⟶ P) [IsOpenImmersion j]
    (hf : f ≫ q = j) : IsPullback f.toImage (𝟙 U) (f.imageι ≫ q) j := by
  have hsq : CommSq f.toImage (𝟙 U) (f.imageι ≫ q) j :=
    ⟨by rw [Category.id_comp, ← Category.assoc, Scheme.Hom.toImage_imageι, hf]⟩

  let s : U ⟶ pullback q j := pullback.lift f (𝟙 U) (by rw [hf, Category.id_comp])
  have hs1 : s ≫ pullback.fst q j = f := pullback.lift_fst _ _ _
  have hs2 : s ≫ pullback.snd q j = 𝟙 U := pullback.lift_snd _ _ _
  have : IsClosedImmersion s := by
    have : IsClosedImmersion (s ≫ pullback.snd q j) := by rw [hs2]; infer_instance
    exact IsClosedImmersion.of_comp s (pullback.snd q j)

  obtain ⟨C, hC, hCs⟩ := (pullback.fst q j).isOpenEmbedding.isInducing.isClosed_iff.mp
    s.isClosedEmbedding.isClosed_range
  have hfC : Set.range f ⊆ C := by
    rintro _ ⟨y, rfl⟩
    have : s y ∈ (pullback.fst q j) ⁻¹' C := by rw [hCs]; exact ⟨y, rfl⟩
    rw [← hs1, Scheme.Hom.comp_apply]
    exact this

  have key : ∀ x : f.image, (f.imageι ≫ q) x ∈ Set.range j → x ∈ Set.range f.toImage := by
    rintro x ⟨y₀, hy₀⟩
    have h1 : f.imageι x ∈ closure (Set.range f) := by
      have h0 : f.imageι x ∈ Set.range f.imageι := ⟨x, rfl⟩
      have h2 : Set.range f.imageι = (f.ker.support : Set T) := f.ker.range_subschemeι
      rw [h2] at h0
      simpa only [Scheme.Hom.support_ker] using h0
    obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := j) (f.imageι x) y₀
      (by rw [← Scheme.Hom.comp_apply, hy₀])
    have hw : w ∈ Set.range s := by
      rw [← hCs]
      show pullback.fst q j w ∈ C
      rw [hw1]
      exact closure_minimal hfC hC h1
    obtain ⟨y, rfl⟩ := hw
    have hfy : f y = pullback.fst q j (s y) := by rw [← Scheme.Hom.comp_apply, hs1]
    refine ⟨y, f.imageι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι, hfy, hw1]

  let u : U ⟶ pullback (f.imageι ≫ q) j := pullback.lift f.toImage (𝟙 U) hsq.w
  have hu1 : u ≫ pullback.fst (f.imageι ≫ q) j = f.toImage := pullback.lift_fst _ _ _
  have hu2 : u ≫ pullback.snd (f.imageι ≫ q) j = 𝟙 U := pullback.lift_snd _ _ _
  have hu : IsIso u := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨?_, ⟨fun w ↦ ?_⟩⟩
    · have : IsOpenImmersion (u ≫ pullback.fst (f.imageι ≫ q) j) := by rw [hu1]; infer_instance
      exact IsOpenImmersion.of_comp u (pullback.fst (f.imageι ≫ q) j)
    · have hx : (f.imageι ≫ q) (pullback.fst (f.imageι ≫ q) j w) ∈ Set.range j :=
        ⟨pullback.snd (f.imageι ≫ q) j w, by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]⟩
      obtain ⟨y, hy⟩ := key _ hx
      refine ⟨y, (pullback.fst (f.imageι ≫ q) j).isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hu1, hy]
  exact IsPullback.of_iso_pullback hsq (asIso u) hu1 hu2

end WeilConjectures.TraceFormula.Glue


