-- Prove2me | Definitions.hex_05.hex_1b.Def_AlgebraicGeometry_Etale_EtaleDesc
-- name    : AlgebraicGeometry_Etale_EtaleDesc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:50.522693+00:00
-- url     : https://prove2.me/theorems/051b8949-8a15-5d48-9b74-3eaa35490493
-- title:
--   Gluing étale lifts over a thickening
-- statement:
--   Let $i:S_0\to S$ be a surjective closed immersion and $Y$ an étale $S_0$-scheme. The file prepares the construction of an étale $S$-scheme $X$ with $X\times_SS_0\cong Y$ by gluing local lifts.
--
--   - `AlgebraicGeometry.Scheme.GlueData.etaleDesc` (public): for gluing data $(U_k)$ and étale morphisms $p_k:U_k\to S$ compatible on overlaps, the induced morphism from the glued scheme to $S$ restricts to each $p_k$ and is étale;
--   - private constructions: the map of base changes induced by a morphism over $S$ (`reductionMap`), the open of a lift corresponding to an open of its reduction (`liftedReductionOpen`), families of étale $S$-schemes whose reductions are open charts of $Y$ (`EtaleLiftedCharts`) and the ring model of an affine lift (`affineLiftRingModel`), gluing data of such charts (`EtaleLiftedGlueData`), the pairwise and triple overlaps with their reductions (`pairOpen`, `pairEtale`, `pairReduction`, `tripleEtale`, `tripleFirst`, `tripleSecond`, `tripleReduction`), and the glued scheme with its reduction (`gluedEtaleReduction`).
--
--   **Formalization Note.** Apart from `etaleDesc`, all declarations of the file are `private`; the companion files access them with `open private`.
-- source:
--   Stacks Project, chapter Étale Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 15.2 (tag 039R), proof, p. 17. Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Section 14 (Glueing schemes), Lemma 14.1 (tag 01JB), p. 24–25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_e3.Def_Algebra_SubmersivePresentation_LiftAcrossNilIdeal
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gluing étale lifts over a thickening -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open FiniteFields.Etale

/-- The morphism from a glued scheme to `S` induced by compatible étale morphisms on the pieces; it is étale. -/
def AlgebraicGeometry.Scheme.GlueData.etaleDesc
    (D : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (p : ∀ k : D.J, D.U k ⟶ S)
    (hCompatible : ∀ k l, D.f k l ≫ p k = (D.t k l ≫ D.f l k) ≫ p l)
    [∀ k, Etale (p k)] :
    {q : D.glued ⟶ S // (∀ k, D.ι k ≫ q = p k) ∧ Etale q} := by
  let q : D.glued ⟶ S := Multicoequalizer.desc D.toGlueData.diagram S p
    (fun a => hCompatible a.1 a.2)
  have hRestriction (k : D.J) : D.ι k ≫ q = p k :=
    Multicoequalizer.π_desc D.toGlueData.diagram S p (fun a => hCompatible a.1 a.2) k
  refine ⟨q, hRestriction, ?_⟩
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (f := q) D.openCover).mpr
  intro k
  change Etale (D.ι k ≫ q)
  rw [hRestriction k]
  infer_instance

namespace WeilConjectures.Descent

open scoped TensorProduct

/-- The map between base changes to `S₀` induced by a morphism of schemes over `S`. -/
private def reductionMap
    {S0 S U V : Scheme.{u}} (i : S0 ⟶ S)
    (p : U ⟶ S) (q : V ⟶ S) (a : U ⟶ V) (ha : a ≫ q = p) :
    pullback p i ⟶ pullback q i :=
  pullback.lift (pullback.fst p i ≫ a) (pullback.snd p i) (by
    rw [Category.assoc, ha]
    exact pullback.condition)

private theorem comp_apply_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (x : X) : g (f x) = h x := by
  subst e
  exact (Scheme.Hom.comp_apply f g x).symm

@[reassoc]
private theorem reductionMap_fst
    {S0 S U V : Scheme.{u}} (i : S0 ⟶ S)
    (p : U ⟶ S) (q : V ⟶ S) (a : U ⟶ V) (ha : a ≫ q = p) :
    reductionMap i p q a ha ≫ pullback.fst q i = pullback.fst p i ≫ a :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem reductionMap_snd
    {S0 S U V : Scheme.{u}} (i : S0 ⟶ S)
    (p : U ⟶ S) (q : V ⟶ S) (a : U ⟶ V) (ha : a ≫ q = p) :
    reductionMap i p q a ha ≫ pullback.snd q i = pullback.snd p i :=
  pullback.lift_snd _ _ _

private theorem reductionMap_congr
    {S0 S U V : Scheme.{u}} (i : S0 ⟶ S)
    (p : U ⟶ S) (q : V ⟶ S) {a a' : U ⟶ V} (ha : a ≫ q = p) (ha' : a' ≫ q = p)
    (h : a = a') : reductionMap i p q a ha = reductionMap i p q a' ha' := by
  subst h
  rfl

private theorem reductionMap_comp
    {S0 S U V W : Scheme.{u}} (i : S0 ⟶ S)
    (p : U ⟶ S) (q : V ⟶ S) (r : W ⟶ S)
    (a : U ⟶ V) (ha : a ≫ q = p) (b : V ⟶ W) (hb : b ≫ r = q) :
    reductionMap i p r (a ≫ b) (by rw [Category.assoc, hb, ha]) =
      reductionMap i p q a ha ≫ reductionMap i q r b hb := by
  apply pullback.hom_ext
  · simp only [Category.assoc, reductionMap_fst, reductionMap_fst_assoc]
  · simp only [Category.assoc, reductionMap_snd]

private theorem reductionMap_isPullback
    {S0 S U V : Scheme.{u}} (i : S0 ⟶ S)
    (p : U ⟶ S) (q : V ⟶ S) (a : U ⟶ V) (ha : a ≫ q = p) :
    IsPullback (reductionMap i p q a ha) (pullback.fst p i)
      (pullback.fst q i) a := by
  apply IsPullback.of_right
    (s := ?_)
    (reductionMap_fst i p q a ha)
    (IsPullback.of_hasPullback q i).flip
  simpa only [reductionMap_snd, ha] using
    (IsPullback.of_hasPullback p i).flip

private theorem reductionMap_open
    {S0 S U V : Scheme.{u}} (i : S0 ⟶ S)
    (p : U ⟶ S) (q : V ⟶ S) (a : U ⟶ V) (ha : a ≫ q = p)
    [openA : IsOpenImmersion a] :
    IsOpenImmersion (reductionMap i p q a ha) :=
  MorphismProperty.of_isPullback
    (reductionMap_isPullback i p q a ha).flip openA

private theorem closedSurjective_homeomorph
    {T U : Scheme.{u}} (j : T ⟶ U)
    [closedJ : IsClosedImmersion j] [surjectiveJ : Surjective j] :
    IsHomeomorph j :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨j.isClosedEmbedding.isEmbedding, j.surjective⟩

/-- The open of an étale `S`-scheme whose reduction is a given open of its base change to `S₀`. -/
private def liftedReductionOpen
    {S0 S : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (W : S.Etale) (O : ((smallEtaleBaseChange i).obj W).left.Opens) :
    W.left.Opens :=
  ⟨pullback.fst W.hom i ''
      (show Set ↥(Limits.pullback W.hom i) from (O : Set ((smallEtaleBaseChange i).obj W).left)),
    (closedSurjective_homeomorph (pullback.fst W.hom i)).isOpenMap _ O.isOpen⟩

private theorem liftedReductionOpen_preimage
    {S0 S : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (W : S.Etale) (O : ((smallEtaleBaseChange i).obj W).left.Opens) :
    (pullback.fst W.hom i) ⁻¹ᵁ liftedReductionOpen i W O = O := by
  apply TopologicalSpace.Opens.ext
  exact Set.preimage_image_eq
    (show Set ↥(Limits.pullback W.hom i) from (O : Set ((smallEtaleBaseChange i).obj W).left))
    (pullback.fst W.hom i).isClosedEmbedding.injective

/-- A family of étale `S`-schemes whose base changes to `S₀` are open charts covering `Y`. -/
private structure EtaleLiftedCharts
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) (Y : S0.Etale) where
  J : Type u
  W : J → S.Etale
  c : ∀ j, ((smallEtaleBaseChange i).obj (W j)).left ⟶ Y.left
  c_over : ∀ j, c j ≫ Y.hom = ((smallEtaleBaseChange i).obj (W j)).hom
  c_open : ∀ j, IsOpenImmersion (c j)
  c_cover : ∀ y : Y.left, ∃ j z, c j z = y

/-- The chart maps of lifted charts are open immersions. Registered as an instance. -/
private instance liftedChartOpenImmersion
    {S0 S : Scheme.{u}} {i : S0 ⟶ S} {Y : S0.Etale}
    (C : EtaleLiftedCharts i Y) (j : C.J) : IsOpenImmersion (C.c j) :=
  C.c_open j

private theorem affine_nil_kernel
    {T U : Scheme.{u}} [affineT : IsAffine T] [affineU : IsAffine U]
    (j : T ⟶ U) [closedJ : IsClosedImmersion j] [surjectiveJ : Surjective j] :
    Function.Surjective j.appTop ∧
      ∀ r ∈ RingHom.ker j.appTop.hom, IsNilpotent r := by
  have hsurj := (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  let specSurjective : Surjective (Spec.map j.appTop) :=
    (MorphismProperty.arrow_mk_iso_iff @Surjective (arrowIsoSpecΓOfIsAffine j)).mp
      surjectiveJ
  have hcomap : Function.Surjective (PrimeSpectrum.comap j.appTop.hom) :=
    (Spec.map j.appTop).surjective
  have hnil : RingHom.ker j.appTop.hom ≤ nilradical Γ(U, ⊤) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (f := j.appTop.hom)).mp hcomap.denseRange
  exact ⟨hsurj, fun r hr ↦ mem_nilradical.mp (hnil hr)⟩

/-- The ring-theoretic model of an affine étale lift over an affine thickening. -/
private def affineLiftRingModel
    {T U V : Scheme.{u}} [affineT : IsAffine T] [affineU : IsAffine U]
    [affineV : IsAffine V] (j : T ⟶ U)
    [closedJ : IsClosedImmersion j] [surjectiveJ : Surjective j]
    (v : V ⟶ T) [etaleV : Etale v] :
    let R := Γ(U, ⊤)
    let I := RingHom.ker j.appTop.hom
    let E : R ⧸ I ≃+* Γ(T, ⊤) :=
      RingHom.quotientKerEquivOfSurjective
        (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
    letI quotientAlgebra : Algebra (R ⧸ I) Γ(V, ⊤) :=
      (v.appTop.hom.comp E.toRingHom).toAlgebra
    Σ C : CommAlgCat.{u} R,
      {e : (C ⧸ I.map (algebraMap R C)) ≃ₐ[R ⧸ I] Γ(V, ⊤) //
        Algebra.Etale R C} := by
  dsimp only
  let R := Γ(U, ⊤)
  let I := RingHom.ker j.appTop.hom
  let E : R ⧸ I ≃+* Γ(T, ⊤) :=
    RingHom.quotientKerEquivOfSurjective
      (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  letI quotientAlgebra : Algebra (R ⧸ I) Γ(V, ⊤) :=
    (v.appTop.hom.comp E.toRingHom).toAlgebra
  have hv : v.appTop.hom.Etale :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := v)).mp etaleV
  have he : E.toRingHom.Etale := RingHom.Etale.of_bijective E.bijective
  letI quotientEtale : Algebra.Etale (R ⧸ I) Γ(V, ⊤) :=
    RingHom.Etale.stableUnderComposition _ _ he hv
  exact Algebra.Etale.liftAcrossNilIdeal R I (affine_nil_kernel j).2 Γ(V, ⊤)

private theorem affineLift_geometry
    {T U V : Scheme.{u}} [affineT : IsAffine T] [affineU : IsAffine U]
    [affineV : IsAffine V] (j : T ⟶ U)
    [closedJ : IsClosedImmersion j] [surjectiveJ : Surjective j]
    (v : V ⟶ T) [etaleV : Etale v] :
    ∃ (W : Scheme.{u}) (p : W ⟶ U),
      IsAffine W ∧ Etale p ∧
      ∃ e : pullback p j ≅ V, e.hom ≫ v = pullback.snd p j := by
  classical
  let R := Γ(U, ⊤)
  let I := RingHom.ker j.appTop.hom
  let E : R ⧸ I ≃+* Γ(T, ⊤) :=
    RingHom.quotientKerEquivOfSurjective
      (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  let quotientAlgebra : Algebra (R ⧸ I) Γ(V, ⊤) :=
    (v.appTop.hom.comp E.toRingHom).toAlgebra
  obtain ⟨C, e, hC⟩ := affineLiftRingModel j v
  let Phi : (R ⧸ I) ⊗[R] C ≃ₐ[R ⧸ I] Γ(V, ⊤) :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C I).symm.trans e
  let r : C →+* Γ(V, ⊤) :=
    Phi.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hPushout : IsPushout j.appTop
      (CommRingCat.ofHom (algebraMap R C)) v.appTop (CommRingCat.ofHom r) := by
    apply (CommRingCat.isPushout_tensorProduct R (R ⧸ I) C).of_iso
      (Iso.refl _) E.toCommRingCatIso (Iso.refl _) Phi.toRingEquiv.toCommRingCatIso
    · ext x
      exact RingHom.quotientKerEquivOfSurjective_apply_mk
        (IsClosedImmersion.isAffine_surjective_of_isAffine j).2 x
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    · ext x
      exact Phi.commutes x
    · ext x
      rfl
  let W := Spec (CommRingCat.of C)
  let p : W ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ U.isoSpec.inv
  let a : V ⟶ W := V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom r)
  have hspec := isPullback_SpecMap_of_isPushout _ _ _ _ hPushout
  have hcart : IsPullback v a j p := by
    apply hspec.of_iso V.isoSpec.symm T.isoSpec.symm (Iso.refl _) U.isoSpec.symm
    · exact Scheme.isoSpec_inv_naturality v
    · simp only [a, Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.inv_hom_id_assoc]
    · exact Scheme.isoSpec_inv_naturality j
    · simp only [p, Iso.symm_hom, Iso.refl_hom, Category.id_comp]
  let etaleC : Algebra.Etale R C := hC
  let etaleSpec : Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr hC)
  have hp : Etale p := by
    dsimp only [p]
    infer_instance
  refine ⟨W, p, inferInstance, hp, hcart.flip.isoPullback.symm, ?_⟩
  exact hcart.flip.isoPullback_inv_snd

private theorem pointLiftedChart
    {S0 S : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (Y : S0.Etale) (y : Y.left) :
    ∃ (W : S.Etale)
      (c : ((smallEtaleBaseChange i).obj W).left ⟶ Y.left),
      c ≫ Y.hom = ((smallEtaleBaseChange i).obj W).hom ∧
      IsOpenImmersion c ∧ y ∈ Set.range c := by
  classical
  obtain ⟨U, hU, hyU, hUtop⟩ :=
    exists_isAffineOpen_mem_and_subset
      (X := S) (x := i (Y.hom y)) (U := ⊤) (by trivial)
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (Y.hom ≫ i) ⁻¹ᵁ U from hyU)
  let affineU : IsAffine U.toScheme := hU
  let affineV : IsAffine V.toScheme := hV
  let T := pullback i U.ι
  let j : T ⟶ U.toScheme := pullback.snd i U.ι
  let closedJ : IsClosedImmersion j := inferInstance
  let surjectiveJ : Surjective j := inferInstance
  let affineT : IsAffine T := isAffine_of_isAffineHom j
  let b : V.toScheme ⟶ U.toScheme := (Y.hom ≫ i).resLE U V hVU
  have hb : (V.ι ≫ Y.hom) ≫ i = b ≫ U.ι := by
    simpa only [Category.assoc] using
      ((Y.hom ≫ i).resLE_comp_ι hVU).symm
  let v : V.toScheme ⟶ T := pullback.lift (V.ι ≫ Y.hom) b hb
  have hv : v ≫ pullback.fst i U.ι = V.ι ≫ Y.hom := pullback.lift_fst _ _ _
  let etaleY : Etale Y.hom := Y.prop
  let etaleComposite : Etale (v ≫ pullback.fst i U.ι) := by
    rw [hv]
    infer_instance
  let etaleV : Etale v := Etale.of_comp v (pullback.fst i U.ι)
  obtain ⟨Z, q, hZ, hq, e, he⟩ := affineLift_geometry j v
  let affineZ : IsAffine Z := hZ
  let etaleQ : Etale q := hq
  let W : S.Etale := CategoryTheory.MorphismProperty.Over.mk ⊤ (q ≫ U.ι) inferInstance
  let a : pullback (q ≫ U.ι) i ≅ pullback q j :=
    pullbackSymmetry (q ≫ U.ι) i ≪≫
      (pullbackLeftPullbackSndIso i U.ι q).symm ≪≫ pullbackSymmetry j q
  let c : ((smallEtaleBaseChange i).obj W).left ⟶ Y.left :=
    a.hom ≫ e.hom ≫ V.ι
  refine ⟨W, c, ?_, ?_, ?_⟩
  · change (a.hom ≫ e.hom ≫ V.ι) ≫ Y.hom = pullback.snd (q ≫ U.ι) i
    calc
      (a.hom ≫ e.hom ≫ V.ι) ≫ Y.hom =
          a.hom ≫ e.hom ≫ v ≫ pullback.fst i U.ι := by
        simp only [Category.assoc, ← hv]
      _ = a.hom ≫ pullback.snd q j ≫ pullback.fst i U.ι := by
        rw [← Category.assoc e.hom v, he]
      _ = pullback.snd (q ≫ U.ι) i := by
        simp only [a, j, Iso.trans_hom, Iso.symm_hom, Category.assoc,
          pullbackSymmetry_hom_comp_snd_assoc, pullbackSymmetry_hom_comp_fst,
          pullbackLeftPullbackSndIso_inv_fst]
  · exact (inferInstance : IsOpenImmersion (a.hom ≫ e.hom ≫ V.ι))
  · have hz : Function.Surjective (a.hom ≫ e.hom) :=
      (a.hom ≫ e.hom).surjective
    obtain ⟨z, hz⟩ := hz ⟨y, hyV⟩
    refine ⟨z, ?_⟩
    change V.ι ((a.hom ≫ e.hom) z) = y
    rw [hz]
    rfl

private theorem liftedCharts_thickening
    {S0 S : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (Y : S0.Etale) : Nonempty (EtaleLiftedCharts i Y) := by
  classical
  choose W c hc hOpen hCover using pointLiftedChart i Y
  exact ⟨{
    J := Y.left
    W := W
    c := c
    c_over := hc
    c_open := hOpen
    c_cover y := ⟨y, hCover y⟩ }⟩

/-- Gluing data of étale `S`-schemes whose base changes are compatible open charts of `Y`. -/
private structure EtaleLiftedGlueData
    {S0 S : Scheme.{u}} (i : S0 ⟶ S) (Y : S0.Etale) where
  D : Scheme.GlueData.{u}
  p : ∀ j : D.J, D.U j ⟶ S
  p_etale : ∀ j, Etale (p j)
  compatible : ∀ j k, D.f j k ≫ p j = (D.t j k ≫ D.f k j) ≫ p k
  c : ∀ j, pullback (p j) i ⟶ Y.left
  c_over : ∀ j, c j ≫ Y.hom = pullback.snd (p j) i
  c_open : ∀ j, IsOpenImmersion (c j)
  c_cover : ∀ y : Y.left, ∃ j z, c j z = y
  overlap : ∀ j k, IsPullback
    (reductionMap i (D.f j k ≫ p j) (p j) (D.f j k) rfl)
    (reductionMap i (D.f j k ≫ p j) (p k)
      (D.t j k ≫ D.f k j) (compatible j k).symm)
    (c j) (c k)

section LiftedPairs

variable {S0 S : Scheme.{u}} (i : S0 ⟶ S)
  [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
  (Y : S0.Etale) (C : EtaleLiftedCharts i Y)

/-- The open of the `j`-th lifted chart lying over the overlap with the `k`-th chart. -/
private def pairOpen (j k : C.J) : (C.W j).left.Opens :=
  liftedReductionOpen i (C.W j) (C.c j ⁻¹ᵁ (C.c k).opensRange)

/-- The pairwise overlap open, as an étale `S`-scheme. -/
private def pairEtale (j k : C.J) : S.Etale := by
  letI chartEtale : Etale (C.W j).hom := (C.W j).prop
  exact CategoryTheory.MorphismProperty.Over.mk ⊤
    ((pairOpen i Y C j k).ι ≫ (C.W j).hom) inferInstance

/-- The reduction of the pairwise overlap to `S₀`. -/
private def pairReduction (j k : C.J) :
    ((smallEtaleBaseChange i).obj (pairEtale i Y C j k)).left ⟶ Y.left :=
  reductionMap i (pairEtale i Y C j k).hom (C.W j).hom
    (pairOpen i Y C j k).ι rfl ≫ C.c j

private theorem pairReduction_over (j k : C.J) :
    pairReduction i Y C j k ≫ Y.hom =
      ((smallEtaleBaseChange i).obj (pairEtale i Y C j k)).hom := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (reductionMap i (pairEtale i Y C j k).hom (C.W j).hom
        (pairOpen i Y C j k).ι rfl ≫ ·) (C.c_over j)).trans
      (reductionMap_snd i (pairEtale i Y C j k).hom (C.W j).hom
        (pairOpen i Y C j k).ι rfl))

private theorem pairReduction_open (j k : C.J) :
    IsOpenImmersion (pairReduction i Y C j k) := by
  have openChart : IsOpenImmersion (C.c j) := C.c_open j
  have openIota : IsOpenImmersion (X := (pairEtale i Y C j k).left) (Y := (C.W j).left)
      (pairOpen i Y C j k).ι :=
    (inferInstance : IsOpenImmersion (pairOpen i Y C j k).ι)
  have openMap : IsOpenImmersion
      (reductionMap i (pairEtale i Y C j k).hom (C.W j).hom
        (pairOpen i Y C j k).ι rfl) := reductionMap_open (openA := openIota) _ _ _ _ _
  exact @IsOpenImmersion.comp _ _ _ _ _ openMap openChart

private theorem pairReduction_range (j k : C.J) :
    Set.range (pairReduction i Y C j k) =
      Set.range (C.c j) ∩ Set.range (C.c k) := by
  let O := pairOpen i Y C j k
  let p := (pairEtale i Y C j k).hom
  let a := reductionMap i p (C.W j).hom O.ι rfl
  apply Set.Subset.antisymm
  · rintro y ⟨r, rfl⟩
    refine ⟨⟨a r, rfl⟩, ?_⟩
    have hmem : a r ∈ (pullback.fst (C.W j).hom i) ⁻¹ᵁ O := by
      change pullback.fst (C.W j).hom i (a r) ∈ O
      have he : pullback.fst (C.W j).hom i (a r) =
          O.ι (pullback.fst p i r) := by
        exact (comp_apply_eq (reductionMap_fst i p (C.W j).hom O.ι rfl) r).trans
          (Scheme.Hom.comp_apply _ _ r)
      rw [he]
      exact (pullback.fst p i r).property
    change a r ∈ (pullback.fst (C.W j).hom i) ⁻¹ᵁ
      liftedReductionOpen i (C.W j) (C.c j ⁻¹ᵁ (C.c k).opensRange) at hmem
    rw [liftedReductionOpen_preimage] at hmem
    exact hmem
  · rintro y ⟨⟨z, rfl⟩, hz⟩
    have hmem : pullback.fst (C.W j).hom i z ∈ O := by
      change z ∈ (pullback.fst (C.W j).hom i) ⁻¹ᵁ
        liftedReductionOpen i (C.W j) (C.c j ⁻¹ᵁ (C.c k).opensRange)
      rw [liftedReductionOpen_preimage]
      exact hz
    let u : O.toScheme := ⟨pullback.fst (C.W j).hom i z, hmem⟩
    obtain ⟨r, hr, hru⟩ := Scheme.exists_preimage_of_isPullback
      (reductionMap_isPullback i p (C.W j).hom O.ι rfl) z u rfl
    refine ⟨r, ?_⟩
    change C.c j (a r) = C.c j z
    exact congrArg (C.c j) hr

private theorem pairOpen_self (j : C.J) : pairOpen i Y C j j = ⊤ := by
  apply TopologicalSpace.Opens.ext
  apply Set.Subset.antisymm
  · exact Set.subset_univ _
  · intro x hx
    obtain ⟨z, hz⟩ := (pullback.fst (C.W j).hom i).surjective x
    exact Exists.intro z
      ⟨(show C.c j z ∈ Set.range (C.c j) from ⟨z, rfl⟩), hz⟩

omit closedI surjectiveI in

private theorem reductionMap_eq_baseChange {A B : S.Etale} (a : A ⟶ B) :
    reductionMap i A.hom B.hom a.left
        (CategoryTheory.MorphismProperty.Over.w a) =
      ((smallEtaleBaseChange i).map a).left := rfl

/-- The triple overlap, as an étale `S`-scheme. -/
private def tripleEtale (j k l : C.J) : S.Etale := by
  let p := pullback.fst (pairOpen i Y C j k).ι (pairOpen i Y C j l).ι ≫
    (pairEtale i Y C j k).hom
  have chartEtale : Etale (C.W j).hom := (C.W j).prop
  have hp : Etale p :=
    (inferInstance : Etale (pullback.fst (pairOpen i Y C j k).ι (pairOpen i Y C j l).ι ≫
      (pairOpen i Y C j k).ι ≫ (C.W j).hom))
  exact CategoryTheory.MorphismProperty.Over.mk ⊤ p hp

/-- The first projection from a triple overlap. -/
private def tripleFirst (j k l : C.J) :
    tripleEtale i Y C j k l ⟶ pairEtale i Y C j k :=
  CategoryTheory.MorphismProperty.Over.homMk (pullback.fst _ _) rfl

/-- The second projection from a triple overlap. -/
private def tripleSecond (j k l : C.J) :
    tripleEtale i Y C j k l ⟶ pairEtale i Y C j l :=
  CategoryTheory.MorphismProperty.Over.homMk (pullback.snd _ _) (by
    change pullback.snd (pairOpen i Y C j k).ι (pairOpen i Y C j l).ι ≫
      ((pairOpen i Y C j l).ι ≫ (C.W j).hom) =
        pullback.fst (pairOpen i Y C j k).ι (pairOpen i Y C j l).ι ≫
          ((pairOpen i Y C j k).ι ≫ (C.W j).hom)
    rw [← Category.assoc, ← pullback.condition, Category.assoc])

/-- The reduction of a triple overlap to `S₀`. -/
private def tripleReduction (j k l : C.J) :
    ((smallEtaleBaseChange i).obj (tripleEtale i Y C j k l)).left ⟶ Y.left :=
  ((smallEtaleBaseChange i).map (tripleFirst i Y C j k l)).left ≫
    pairReduction i Y C j k

private theorem tripleReduction_second (j k l : C.J) :
    tripleReduction i Y C j k l =
      ((smallEtaleBaseChange i).map (tripleSecond i Y C j k l)).left ≫
        pairReduction i Y C j l := by
  dsimp only [tripleReduction, pairReduction]
  rw [← reductionMap_eq_baseChange, ← reductionMap_eq_baseChange]
  simp only [← Category.assoc]
  congr 1
  exact (reductionMap_comp i (tripleEtale i Y C j k l).hom (pairEtale i Y C j k).hom
      (C.W j).hom (tripleFirst i Y C j k l).left
      (CategoryTheory.MorphismProperty.Over.w (tripleFirst i Y C j k l))
      (pairOpen i Y C j k).ι rfl).symm.trans
    ((reductionMap_congr i (tripleEtale i Y C j k l).hom (C.W j).hom _ _
      (pullback.condition (f := (pairOpen i Y C j k).ι) (g := (pairOpen i Y C j l).ι))).trans
      (reductionMap_comp i (tripleEtale i Y C j k l).hom (pairEtale i Y C j l).hom
        (C.W j).hom (tripleSecond i Y C j k l).left
        (CategoryTheory.MorphismProperty.Over.w (tripleSecond i Y C j k l))
        (pairOpen i Y C j l).ι rfl))

private theorem tripleReduction_open (j k l : C.J) :
    IsOpenImmersion (tripleReduction i Y C j k l) := by
  have openPair : IsOpenImmersion (pairReduction i Y C j k) :=
    pairReduction_open i Y C j k
  have openFst : IsOpenImmersion (tripleFirst i Y C j k l).left :=
    (inferInstance : IsOpenImmersion
      (pullback.fst (pairOpen i Y C j k).ι (pairOpen i Y C j l).ι))
  have openFirst : IsOpenImmersion
      (((smallEtaleBaseChange i).map (tripleFirst i Y C j k l)).left) :=
    reductionMap_open (openA := openFst) i (tripleEtale i Y C j k l).hom
      (pairEtale i Y C j k).hom (tripleFirst i Y C j k l).left
      (CategoryTheory.MorphismProperty.Over.w (tripleFirst i Y C j k l))
  exact @IsOpenImmersion.comp _ _ _ _ _ openFirst openPair

private theorem range_into_lifted_open
    {Z : Scheme.{u}} (q : Z ⟶ S) (W : S.Etale)
    (g : Z ⟶ W.left) (hg : g ≫ W.hom = q)
    (O : ((smallEtaleBaseChange i).obj W).left.Opens)
    (h : ∀ r : ↥(pullback q i), reductionMap i q W.hom g hg r ∈ O) :
    Set.range g ⊆ Set.range (liftedReductionOpen i W O).ι := by
  rintro z ⟨x, rfl⟩
  obtain ⟨r, hr⟩ := (pullback.fst q i).surjective x
  have hm : g x ∈ liftedReductionOpen i W O := by
    refine Exists.intro (reductionMap i q W.hom g hg r) ⟨h r, ?_⟩
    calc
      pullback.fst W.hom i (reductionMap i q W.hom g hg r) =
          g (pullback.fst q i r) :=
        (comp_apply_eq (reductionMap_fst i q W.hom g hg) r).trans
          (Scheme.Hom.comp_apply _ _ r)
      _ = g x := by rw [hr]
  exact ⟨⟨g x, hm⟩, rfl⟩

omit closedI surjectiveI in

private theorem baseChange_map_comp_left {A B D : S.Etale} (f : A ⟶ B) (g : B ⟶ D) :
    ((smallEtaleBaseChange i).map (f ≫ g)).left =
      ((smallEtaleBaseChange i).map f).left ≫ ((smallEtaleBaseChange i).map g).left :=
  (congrArg (fun x => x.left) (CategoryTheory.Functor.map_comp (smallEtaleBaseChange i) f g)).trans
    (CategoryTheory.MorphismProperty.Comma.comp_left _ _)

end LiftedPairs

set_option maxHeartbeats 400000 in

/-- The étale `S`-scheme glued from lifted charts, with an isomorphism of its base change to `Y`. -/
private def gluedEtaleReduction
    {S0 S : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (Y : S0.Etale) (C : EtaleLiftedGlueData i Y) :
    Σ X : S.Etale, (smallEtaleBaseChange i).obj X ≅ Y := by
  classical
  let D := C.D
  letI etaleCharts : ∀ j, Etale (C.p j) := C.p_etale
  letI openCharts : ∀ j, IsOpenImmersion (C.c j) := C.c_open
  obtain ⟨q, hq, hqEtale⟩ := D.etaleDesc C.p C.compatible
  letI etaleQ : Etale q := hqEtale
  let V : Y.left.OpenCover :=
    { I₀ := D.J
      X j := pullback (C.p j) i
      f := C.c
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨C.c_cover, inferInstance⟩ }
  let k (j : D.J) : pullback (C.p j) i ⟶ D.glued :=
    pullback.fst (C.p j) i ≫ D.ι j
  have hk (j l : D.J) :
      pullback.fst (C.c j) (C.c l) ≫ k j =
        pullback.snd (C.c j) (C.c l) ≫ k l := by
    apply (cancel_epi (C.overlap j l).isoPullback.hom).mp
    simp only [← Category.assoc, IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_snd]
    dsimp only [k]
    simp only [Category.assoc, reductionMap_fst_assoc]
    rw [D.glue_condition j l]
  let h : Y.left ⟶ D.glued := V.glueMorphisms k hk
  have hchart (j : D.J) :
      C.c j ≫ h = pullback.fst (C.p j) i ≫ D.ι j :=
    V.ι_glueMorphisms k hk j
  have hover : h ≫ q = Y.hom ≫ i := by
    apply V.hom_ext
    intro j
    calc
      C.c j ≫ (h ≫ q) = (C.c j ≫ h) ≫ q := (Category.assoc _ _ _).symm
      _ = (pullback.fst (C.p j) i ≫ D.ι j) ≫ q := by rw [hchart j]
      _ = pullback.fst (C.p j) i ≫ C.p j := by rw [Category.assoc, hq j]
      _ = pullback.snd (C.p j) i ≫ i := pullback.condition
      _ = C.c j ≫ (Y.hom ≫ i) := by rw [← C.c_over j, Category.assoc]
  have hpreimage (j : D.J) :
      h ⁻¹ᵁ (D.ι j).opensRange = (C.c j).opensRange := by
    apply TopologicalSpace.Opens.ext
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx⟩
      obtain ⟨l, z, rfl⟩ := C.c_cover y
      have hz : D.ι l (pullback.fst (C.p l) i z) = D.ι j x := by
        calc
          D.ι l (pullback.fst (C.p l) i z) = h (C.c l z) := by
            simpa only [Scheme.Hom.comp_apply] using
              congrArg (fun a => a z) (hchart l).symm
          _ = D.ι j x := hx.symm
      obtain ⟨v, hv, hvj⟩ := (D.ι_eq_iff l j _ _).mp hz
      have hbase : (D.f l j ≫ C.p l) v =
          i (pullback.snd (C.p l) i z) := by
        change C.p l (D.f l j v) = i (pullback.snd (C.p l) i z)
        rw [hv]
        exact comp_apply_eq (pullback.condition (f := C.p l) (g := i)) z
      obtain ⟨r, hr, hrs⟩ :=
        Scheme.Pullback.exists_preimage_pullback v (pullback.snd (C.p l) i z) hbase
      let a := reductionMap i (D.f l j ≫ C.p l) (C.p l) (D.f l j) rfl
      let b := reductionMap i (D.f l j ≫ C.p l) (C.p j)
        (D.t l j ≫ D.f j l) (C.compatible l j).symm
      have har : a r = z := by
        apply (pullback.fst (C.p l) i).isClosedEmbedding.injective
        calc
          pullback.fst (C.p l) i (a r) =
              D.f l j (pullback.fst (D.f l j ≫ C.p l) i r) := by
            simpa only [Scheme.Hom.comp_apply] using
              congrArg (fun t => t r)
                (reductionMap_fst i _ _ (D.f l j) rfl)
          _ = D.f l j v := by rw [hr]
          _ = pullback.fst (C.p l) i z := hv
      refine ⟨b r, ?_⟩
      calc
        C.c j (b r) = C.c l (a r) := by
          simpa only [Scheme.Hom.comp_apply] using
            congrArg (fun t => t r) (C.overlap l j).w.symm
        _ = C.c l z := by rw [har]
    · rintro y ⟨z, rfl⟩
      refine ⟨pullback.fst (C.p j) i z, ?_⟩
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun a => a z) (hchart j).symm
  have hcart (j : D.J) :
      IsPullback (pullback.fst (C.p j) i) (C.c j) (D.ι j) h :=
    IsOpenImmersion.isPullback _ _ _ _ (hchart j) (hpreimage j)
  have hlocal (j : D.J) :
      IsPullback (D.openCover.pullbackHom h j)
        ((D.openCover.pullback₁ h).f j ≫ Y.hom) (D.ι j ≫ q) i := by
    refine (congrArg (fun t : D.U j ⟶ S => IsPullback (D.openCover.pullbackHom h j)
      ((D.openCover.pullback₁ h).f j ≫ Y.hom) t i) (hq j)).mpr ?_
    let e := (hcart j).flip.isoPullback
    apply IsPullback.of_iso_pullback
      (i := e.symm)
      (CommSq.mk (by
        change pullback.snd h (D.ι j) ≫ C.p j =
          (pullback.fst h (D.ι j) ≫ Y.hom) ≫ i
        rw [← hq j, ← Category.assoc, ← pullback.condition, Category.assoc, hover,
          ← Category.assoc]))
    · change e.inv ≫ pullback.fst (C.p j) i = pullback.snd h (D.ι j)
      exact (hcart j).flip.isoPullback_inv_snd
    · change e.inv ≫ pullback.snd (C.p j) i =
          pullback.fst h (D.ι j) ≫ Y.hom
      rw [← C.c_over j, ← Category.assoc,
        (hcart j).flip.isoPullback_inv_fst]
  have hglobal : IsPullback h Y.hom q i :=
    Scheme.isPullback_of_openCover h Y.hom q i D.openCover hlocal
  let X : S.Etale := CategoryTheory.MorphismProperty.Over.mk ⊤ q hqEtale
  refine ⟨X, ?_⟩
  exact CategoryTheory.MorphismProperty.Over.isoMk hglobal.isoPullback.symm
    hglobal.isoPullback_inv_snd

end WeilConjectures.Descent


