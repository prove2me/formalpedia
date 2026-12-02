-- Prove2me | Definitions.hex_65.hex_31.Def_HodgeComputerFPT_GlobalOneForm_GlueTwoAffine
-- name    : HodgeComputerFPT_GlobalOneForm_GlueTwoAffine
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:20:25.698302+00:00
-- url     : https://prove2.me/theorems/6531df69-1a63-5e2a-86fd-985b58bb6099
-- title:
--   HodgeComputer definitions: GlobalOneForm GlueTwoAffine
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_GlueTwoAffine` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_87.hex_62.Def_HodgeComputerFPT_GlobalOneForm_CurveCDeRham
import Definitions.hex_b0.hex_00.Def_HodgeComputerFPT_CurveDvrTraceAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

section GlueTwoAffineDefs

structure GlueTwoAffineData (K : Type) [CommRing K] where
  B₀ : Type
  B₁ : Type
  B₀₁ : Type
  [r₀ : CommRing B₀]
  [r₁ : CommRing B₁]
  [r₀₁ : CommRing B₀₁]
  [a₀ : Algebra K B₀]
  [a₁ : Algebra K B₁]
  [a₀₁ : Algebra K B₀₁]
  inc₀ : B₀ →ₐ[K] B₀₁
  inc₁ : B₁ →ₐ[K] B₀₁
  s₀ : B₀
  s₁ : B₁
  hloc₀ : @IsLocalization.Away B₀ _ s₀ B₀₁ _ inc₀.toRingHom.toAlgebra
  hloc₁ : @IsLocalization.Away B₁ _ s₁ B₀₁ _ inc₁.toRingHom.toAlgebra
  hinv : inc₀ s₀ * inc₁ s₁ = 1

attribute [instance] GlueTwoAffineData.r₀ GlueTwoAffineData.r₁ GlueTwoAffineData.r₀₁
  GlueTwoAffineData.a₀ GlueTwoAffineData.a₁ GlueTwoAffineData.a₀₁

namespace GlueTwoAffineData

variable {K : Type} [CommRing K] (G : GlueTwoAffineData K)

noncomputable def f₀ : Spec (CommRingCat.of G.B₀₁) ⟶ Spec (CommRingCat.of G.B₀) :=
  Spec.map (CommRingCat.ofHom G.inc₀.toRingHom)

noncomputable def f₁ : Spec (CommRingCat.of G.B₀₁) ⟶ Spec (CommRingCat.of G.B₁) :=
  Spec.map (CommRingCat.ofHom G.inc₁.toRingHom)

instance instOpenImmersion_f₀ : IsOpenImmersion G.f₀ := by
  let _ : Algebra G.B₀ G.B₀₁ := G.inc₀.toRingHom.toAlgebra
  have _ : IsLocalization.Away G.s₀ G.B₀₁ := G.hloc₀
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization G.s₀

instance instOpenImmersion_f₁ : IsOpenImmersion G.f₁ := by
  let _ : Algebra G.B₁ G.B₀₁ := G.inc₁.toRingHom.toAlgebra
  have _ : IsLocalization.Away G.s₁ G.B₀₁ := G.hloc₁
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization G.s₁

noncomputable abbrev glueData : Scheme.GlueData.{0} :=
  FptNormContactMap.glueTwo G.f₀ G.f₁ (Iso.refl _)

noncomputable abbrev scheme : Scheme.{0} := G.glueData.glued

instance instOpenImmersion_ι (b : Bool) : IsOpenImmersion (G.glueData.ι b) :=
  G.glueData.ι_isOpenImmersion b

noncomputable abbrev openCover : G.scheme.OpenCover where
  I₀ := Bool
  X b := if b then Spec (CommRingCat.of G.B₁) else Spec (CommRingCat.of G.B₀)
  f b := G.glueData.ι b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => G.glueData.ι_isOpenImmersion b⟩
    obtain ⟨b, y, hy⟩ := G.glueData.ι_jointly_surjective x
    exact ⟨b, y, hy⟩

private noncomputable def glueChart {Y : Scheme.{0}}
    (φ₀ : Spec (CommRingCat.of G.B₀) ⟶ Y) (φ₁ : Spec (CommRingCat.of G.B₁) ⟶ Y) :
    ∀ b : Bool, (if b then Spec (CommRingCat.of G.B₁) else Spec (CommRingCat.of G.B₀)) ⟶ Y
  | false => φ₀
  | true => φ₁

private lemma glueCompat {Y : Scheme.{0}}
    (φ₀ : Spec (CommRingCat.of G.B₀) ⟶ Y) (φ₁ : Spec (CommRingCat.of G.B₁) ⟶ Y)
    (hcompat : G.f₀ ≫ φ₀ = G.f₁ ≫ φ₁) (i j : Bool) :
    Limits.pullback.fst (G.glueData.ι i) (G.glueData.ι j) ≫ G.glueChart φ₀ φ₁ i =
      Limits.pullback.snd (G.glueData.ι i) (G.glueData.ι j) ≫ G.glueChart φ₀ φ₁ j := by
  let iso := Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _)
    (G.glueData.vPullbackConeIsLimit i j)
  rw [← cancel_epi iso.inv]
  have hfst : iso.inv ≫ Limits.pullback.fst (G.glueData.ι i) (G.glueData.ι j) = G.glueData.f i j :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.left
  have hsnd : iso.inv ≫ Limits.pullback.snd (G.glueData.ι i) (G.glueData.ι j) =
      G.glueData.t i j ≫ G.glueData.f j i :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.right
  rw [reassoc_of% hfst, reassoc_of% hsnd]
  cases i <;> cases j
  · rfl
  · change G.f₀ ≫ φ₀ = 𝟙 _ ≫ G.f₁ ≫ φ₁
    rw [Category.id_comp]; exact hcompat
  · change G.f₁ ≫ φ₁ = 𝟙 _ ≫ G.f₀ ≫ φ₀
    rw [Category.id_comp]; exact hcompat.symm
  · rfl

/-- Glue any two morphisms `φ₀ : Spec B₀ ⟶ Y`, `φ₁ : Spec B₁ ⟶ Y` agreeing on `Spec B₀₁`. -/
noncomputable def glueHom {Y : Scheme.{0}}
    (φ₀ : Spec (CommRingCat.of G.B₀) ⟶ Y) (φ₁ : Spec (CommRingCat.of G.B₁) ⟶ Y)
    (hcompat : G.f₀ ≫ φ₀ = G.f₁ ≫ φ₁) : G.scheme ⟶ Y :=
  G.openCover.glueMorphisms (G.glueChart φ₀ φ₁) (G.glueCompat φ₀ φ₁ hcompat)

lemma ι_false_comp_glueHom {Y : Scheme.{0}}
    (φ₀ : Spec (CommRingCat.of G.B₀) ⟶ Y) (φ₁ : Spec (CommRingCat.of G.B₁) ⟶ Y)
    (hcompat : G.f₀ ≫ φ₀ = G.f₁ ≫ φ₁) :
    G.glueData.ι false ≫ G.glueHom φ₀ φ₁ hcompat = φ₀ := by
  unfold glueHom
  exact G.openCover.ι_glueMorphisms (G.glueChart φ₀ φ₁) (G.glueCompat φ₀ φ₁ hcompat) false

lemma ι_true_comp_glueHom {Y : Scheme.{0}}
    (φ₀ : Spec (CommRingCat.of G.B₀) ⟶ Y) (φ₁ : Spec (CommRingCat.of G.B₁) ⟶ Y)
    (hcompat : G.f₀ ≫ φ₀ = G.f₁ ≫ φ₁) :
    G.glueData.ι true ≫ G.glueHom φ₀ φ₁ hcompat = φ₁ := by
  unfold glueHom
  exact G.openCover.ι_glueMorphisms (G.glueChart φ₀ φ₁) (G.glueCompat φ₀ φ₁ hcompat) true

/-- Structure morphism `sX : G.scheme ⟶ Spec K`. -/
noncomputable def sX : G.scheme ⟶ Spec (CommRingCat.of K) :=
  G.glueHom
    (Spec.map (CommRingCat.ofHom (algebraMap K G.B₀)))
    (Spec.map (CommRingCat.ofHom (algebraMap K G.B₁)))
    (by
      rw [f₀, f₁, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
      change G.inc₀ (algebraMap K G.B₀ c) = G.inc₁ (algebraMap K G.B₁ c)
      rw [G.inc₀.commutes, G.inc₁.commutes])

lemma ι_false_comp_sX :
    G.glueData.ι false ≫ G.sX = Spec.map (CommRingCat.ofHom (algebraMap K G.B₀)) :=
  G.ι_false_comp_glueHom _ _ _

lemma ι_true_comp_sX :
    G.glueData.ι true ≫ G.sX = Spec.map (CommRingCat.ofHom (algebraMap K G.B₁)) :=
  G.ι_true_comp_glueHom _ _ _

noncomputable abbrev U₀ : G.scheme.Opens := (G.glueData.ι false).opensRange
noncomputable abbrev U₁ : G.scheme.Opens := (G.glueData.ι true).opensRange

lemma isAffineOpen_U₀ : IsAffineOpen G.U₀ := by
  have : IsAffine (G.glueData.U false) := inferInstanceAs (IsAffine (Spec (CommRingCat.of G.B₀)))
  exact AlgebraicGeometry.isAffineOpen_opensRange (G.glueData.ι false)

lemma isAffineOpen_U₁ : IsAffineOpen G.U₁ := by
  have : IsAffine (G.glueData.U true) := inferInstanceAs (IsAffine (Spec (CommRingCat.of G.B₁)))
  exact AlgebraicGeometry.isAffineOpen_opensRange (G.glueData.ι true)

lemma sup_U₀_U₁ : G.U₀ ⊔ G.U₁ = ⊤ := by
  apply Opens.ext; ext x
  change x ∈ G.U₀ ∨ x ∈ G.U₁ ↔ True
  simp only [iff_true]
  obtain ⟨b, y, hy⟩ := G.glueData.ι_jointly_surjective x
  cases b
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

noncomputable def ι₀₁ : Spec (CommRingCat.of G.B₀₁) ⟶ G.scheme :=
  G.f₀ ≫ G.glueData.ι false

lemma ι₀₁_eq_right : G.ι₀₁ = G.f₁ ≫ G.glueData.ι true := by
  have h := G.glueData.glue_condition false true
  simpa [ι₀₁, glueData, FptNormContactMap.glueTwo] using h.symm

instance instOpenImmersion_ι₀₁ : IsOpenImmersion G.ι₀₁ :=
  MorphismProperty.comp_mem _ _ _ G.instOpenImmersion_f₀ (G.glueData.ι_isOpenImmersion false)

lemma opensRange_ι₀₁ : G.ι₀₁.opensRange = G.U₀ ⊓ G.U₁ := by
  have hpb := G.glueData.vPullbackConeIsLimit false true
  let iso := Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _) hpb
  have hfst : iso.inv ≫ Limits.pullback.fst (G.glueData.ι false) (G.glueData.ι true) = G.f₀ :=
    Limits.IsLimit.conePointUniqueUpToIso_inv_comp _ _ Limits.WalkingCospan.left
  apply Opens.ext; ext x
  change x ∈ Set.range G.ι₀₁.base ↔ x ∈ G.U₀ ∧ x ∈ G.U₁
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨G.f₀.base z, rfl⟩, ?_⟩
    rw [ι₀₁_eq_right]; exact ⟨G.f₁.base z, rfl⟩
  · rintro ⟨⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩⟩
    obtain ⟨w, hwl, _⟩ := Scheme.Pullback.exists_preimage_pullback y₀ y₁ (hy₀.trans hy₁.symm)
    refine ⟨iso.hom.base w, ?_⟩
    have hcomp : iso.hom ≫ G.ι₀₁ = Limits.pullback.fst (G.glueData.ι false) (G.glueData.ι true) ≫ G.glueData.ι false := by
      change iso.hom ≫ G.f₀ ≫ G.glueData.ι false = _
      rw [← hfst, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    calc G.ι₀₁.base (iso.hom.base w) = (iso.hom ≫ G.ι₀₁).base w := rfl
      _ = (Limits.pullback.fst (G.glueData.ι false) (G.glueData.ι true) ≫ G.glueData.ι false).base w := by rw [hcomp]
      _ = (G.glueData.ι false).base ((Limits.pullback.fst (G.glueData.ι false) (G.glueData.ι true)).base w) := rfl
      _ = (G.glueData.ι false).base y₀ := by rw [hwl]
      _ = x := hy₀

lemma isAffineOpen_U₀_inf_U₁ : IsAffineOpen (G.U₀ ⊓ G.U₁) := by
  rw [← G.opensRange_ι₀₁]
  exact AlgebraicGeometry.isAffineOpen_opensRange G.ι₀₁

noncomputable def secEquiv0 : HodgeComputer.CechDeRham.Sec G.sX G.U₀ ≃ₐ[K] G.B₀ :=
  secEquivOfOpenImmersion G.sX (G.glueData.ι false) G.ι_false_comp_sX rfl

noncomputable def secEquiv1 : HodgeComputer.CechDeRham.Sec G.sX G.U₁ ≃ₐ[K] G.B₁ :=
  secEquivOfOpenImmersion G.sX (G.glueData.ι true) G.ι_true_comp_sX rfl

noncomputable def secEquiv01 : HodgeComputer.CechDeRham.Sec G.sX (G.U₀ ⊓ G.U₁) ≃ₐ[K] G.B₀₁ :=
  secEquivOfOpenImmersion G.sX G.ι₀₁
    (by
      rw [ι₀₁, Category.assoc, G.ι_false_comp_sX, f₀, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
      exact G.inc₀.commutes c)
    G.opensRange_ι₀₁

noncomputable def globalSecOfPair (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁) :
    Γ(G.scheme, ⊤) :=
  let φ₀ : Spec (CommRingCat.of G.B₀) ⟶ Spec (CommRingCat.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval ϖ₀ : K[X] →ₐ[K] G.B₀).toRingHom)
  let φ₁ : Spec (CommRingCat.of G.B₁) ⟶ Spec (CommRingCat.of K[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.aeval ϖ₁ : K[X] →ₐ[K] G.B₁).toRingHom)
  let hcompat : G.f₀ ≫ φ₀ = G.f₁ ≫ φ₁ := by
    rw [f₀, f₁, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext
    have h1 : G.inc₀.comp (Polynomial.aeval ϖ₀) = G.inc₁.comp (Polynomial.aeval ϖ₁) := by
      apply Polynomial.algHom_ext; simp [hϖ]
    exact congrArg AlgHom.toRingHom h1
  (G.glueHom φ₀ φ₁ hcompat).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K[X])).inv.hom Polynomial.X)

noncomputable def secEquivBasicOpenAway {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (r : Γ(X, ⊤)) {V : X.Opens} (hV : IsAffineOpen V)
    {B BL : Type} [CommRing B] [CommRing BL] [Algebra K B] [Algebra K BL]
    (eV : HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] B) (incL : B →ₐ[K] BL)
    (hloc : @IsLocalization.Away B _ (eV (HodgeComputer.CechDeRham.secRes sX le_top r)) BL _ incL.toRingHom.toAlgebra) :
    let j := (X.basicOpen r).ι
    HodgeComputer.CechDeRham.Sec (j ≫ sX) (j ⁻¹ᵁ V) ≃ₐ[K] BL := by
  intro j
  let rV : Γ(X, V) := HodgeComputer.CechDeRham.secRes sX le_top r
  have hImg : j ''ᵁ (j ⁻¹ᵁ V) = X.basicOpen rV := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm,
      ← Scheme.basicOpen_res _ _ (homOfLE le_top).op]
    rfl
  letI : Algebra Γ(X, V) Γ(X, X.basicOpen rV) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le rV)).op).hom.toAlgebra
  haveI hLocScheme : IsLocalization.Away rV Γ(X, X.basicOpen rV) :=
    hV.isLocalization_basicOpen rV
  let eImg : HodgeComputer.CechDeRham.Sec (j ≫ sX) (j ⁻¹ᵁ V) ≃ₐ[K] HodgeComputer.CechDeRham.Sec sX (X.basicOpen rV) :=
    { toRingEquiv := ((j.appIso (j ⁻¹ᵁ V)).symm ≪≫ X.presheaf.mapIso (eqToIso hImg.symm).op).commRingCatIsoToRingEquiv
      commutes' := fun c => by
        have he1 : j ⁻¹ᵁ V ≤ (j ≫ sX) ⁻¹ᵁ ⊤ := fun _ _ => trivial
        have he2 : X.basicOpen rV ≤ sX ⁻¹ᵁ ⊤ := fun _ _ => trivial
        change (X.presheaf.map (eqToHom hImg.symm).op).hom (((j.appIso (j ⁻¹ᵁ V)).inv).hom
          (((j ≫ sX).appLE ⊤ (j ⁻¹ᵁ V) he1).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c))) =
          (sX.appLE ⊤ (X.basicOpen rV) he2).hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)
        have hcomp : (j ≫ sX).appLE ⊤ (j ⁻¹ᵁ V) he1 ≫ (j.appIso (j ⁻¹ᵁ V)).inv ≫
            X.presheaf.map (eqToHom hImg.symm).op = sX.appLE ⊤ (X.basicOpen rV) he2 := by
          rw [Subsingleton.elim (eqToHom hImg.symm) (homOfLE hImg.symm.le),
            Scheme.Hom.comp_appLE_assoc]
          have he1' : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ (sX ⁻¹ᵁ ⊤) := fun _ _ => trivial
          change sX.app ⊤ ≫ j.appLE (sX ⁻¹ᵁ ⊤) (j ⁻¹ᵁ V) he1' ≫
            (j.appIso (j ⁻¹ᵁ V)).inv ≫ X.presheaf.map (homOfLE hImg.symm.le).op =
            sX.appLE ⊤ (X.basicOpen rV) he2
          rw [Scheme.Hom.appLE_appIso_inv_assoc, Scheme.Hom.app_eq_appLE,
            Scheme.Hom.appLE_map_assoc, Scheme.Hom.appLE_map]
        simpa only [← Category.assoc, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] using
          congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom c)) hcomp }
  let eVR : Γ(X, V) ≃+* B := eV.toRingEquiv
  letI : Algebra Γ(X, V) BL := (incL.toRingHom.comp eVR.toRingHom).toAlgebra
  haveI hLocBL : IsLocalization.Away rV BL := by
    let _ : Algebra B BL := incL.toRingHom.toAlgebra
    have _ : IsLocalization.Away (eVR rV) BL := hloc
    exact
      { map_units := fun ⟨_, k, rfl⟩ => by
          change IsUnit (incL (eVR (rV ^ k)))
          rw [map_pow, map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (S := BL) (eVR rV)).pow k
        surj := fun z => by
          obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (eVR rV)) z
          refine ⟨⟨eVR.symm b, ⟨rV ^ k, k, rfl⟩⟩, ?_⟩
          change z * incL (eVR (rV ^ k)) = incL (eVR (eVR.symm b))
          rw [map_pow, map_pow, eVR.apply_symm_apply]
          simpa only [map_pow, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h
        exists_of_eq := fun {x y} h => by
          change incL (eVR x) = incL (eVR y) at h
          obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (eVR rV)) h
          refine ⟨⟨rV ^ k, k, rfl⟩, eVR.injective ?_⟩
          simpa [map_mul, map_pow] using hk }
  let eLoc : Γ(X, X.basicOpen rV) ≃+* BL :=
    (IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers rV)
      (T := Submonoid.powers rV)
      (S := Γ(X, X.basicOpen rV)) (Q := BL) (RingEquiv.refl _) (by simp))
  let eLocAlg : HodgeComputer.CechDeRham.Sec sX (X.basicOpen rV) ≃ₐ[K] BL :=
    { toRingEquiv := eLoc
      commutes' := fun c => by
        have hres : algebraMap K (HodgeComputer.CechDeRham.Sec sX (X.basicOpen rV)) c =
            algebraMap Γ(X, V) Γ(X, X.basicOpen rV) (algebraMap K (HodgeComputer.CechDeRham.Sec sX V) c) :=
          (HodgeComputer.CechDeRham.secRes sX (X.basicOpen_le rV)).commutes c |>.symm
        rw [hres]
        have heq := IsLocalization.ringEquivOfRingEquiv_eq (M := Submonoid.powers rV)
          (T := Submonoid.powers rV)
          (S := Γ(X, X.basicOpen rV)) (Q := BL)
          (j := RingEquiv.refl _) (H := by simp) (algebraMap K (HodgeComputer.CechDeRham.Sec sX V) c)
        change eLoc _ = _
        rw [heq]
        change incL (eV (algebraMap K (HodgeComputer.CechDeRham.Sec sX V) c)) = algebraMap K BL c
        rw [eV.commutes, incL.commutes] }
  exact eImg.trans eLocAlg

end GlueTwoAffineData

/-- Bundled localization-clearing & 2-chart gluing theorems (`Part 3C-1`). -/
structure GlueTwoAffineBundle : Prop where
  isLocalization_away_of_dvr_irreducible : ∀ {D L : Type} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [Field L] [Algebra D L] [IsFractionRing D L]
    {ϖ : D} (_hϖ : Irreducible ϖ),
    IsLocalization.Away ϖ L
  isLocalization_away_integralClosure_of_clear : ∀ {A B M : Type}
    [CommRing A] [CommRing B] [CommRing M]
    [Algebra A B] [Algebra A M] [Algebra B M] [IsScalarTower A B M]
    (s : A) (_hs_unit : IsUnit (algebraMap A B s))
    (_hclear : ∀ b : B, ∃ N : ℕ, ∃ a : A, algebraMap A B s ^ N * b = algebraMap A B a),
    let IA := integralClosure A M
    let IB := integralClosure B M
    let inc : IA →+* IB :=
      { toFun := fun x => ⟨x.1, x.2.tower_top (R := A)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let _ : Algebra IA IB := inc.toAlgebra
    IsLocalization.Away (⟨algebraMap A M s, isIntegral_algebraMap⟩ : IA) IB
  laurent_clear_T : ∀ {D : Type} [CommRing D] (b : D[T;T⁻¹]),
    ∃ N : ℕ, ∃ a : D[X], (LaurentPolynomial.T (1 : ℤ) : D[T;T⁻¹]) ^ N * b = Polynomial.toLaurent a
  laurent_clear_Tinv : ∀ {K D : Type} [CommRing K] [CommRing D] [Algebra K D] (b : D[T;T⁻¹]),
    ∃ N : ℕ, ∃ a : D[X],
      (LaurentPolynomial.T (-1 : ℤ) : D[T;T⁻¹]) ^ N * b = FptCech.toLaurentInvAlgHom K D a
  poly_clear_away : ∀ {D L : Type} [CommRing D] [CommRing L] [Algebra D L]
    {ϖ : D} [IsLocalization.Away ϖ L] (p : L[X]),
    ∃ N : ℕ, ∃ a : D[X], Polynomial.C (algebraMap D L ϖ) ^ N * p = Polynomial.map (algebraMap D L) a
  laurent_clear_away : ∀ {K D L : Type} [CommRing K] [CommRing D] [CommRing L]
    [Algebra K D] [Algebra K L] [Algebra D L] [IsScalarTower K D L]
    {ϖ : D} [IsLocalization.Away ϖ L] (b : L[T;T⁻¹]),
    ∃ N : ℕ, ∃ a : D[T;T⁻¹],
      (LaurentPolynomial.C (algebraMap D L ϖ) : L[T;T⁻¹]) ^ N * b =
        FptCech.laurentBaseChangeAlgHom K D L a
  isSeparated_sX : ∀ {K : Type} [CommRing K] (G : GlueTwoAffineData K), IsSeparated G.sX
  secEquiv01_res_left : ∀ {K : Type} [CommRing K] (G : GlueTwoAffineData K) (x : HodgeComputer.CechDeRham.Sec G.sX G.U₀),
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX inf_le_left x) = G.inc₀ (G.secEquiv0 x)
  secEquiv01_res_right : ∀ {K : Type} [CommRing K] (G : GlueTwoAffineData K) (x : HodgeComputer.CechDeRham.Sec G.sX G.U₁),
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX inf_le_right x) = G.inc₁ (G.secEquiv1 x)
  secEquiv0_globalSecOfPair : ∀ {K : Type} [CommRing K] (G : GlueTwoAffineData K) (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁),
    G.secEquiv0 (HodgeComputer.CechDeRham.secRes G.sX le_top (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = ϖ₀
  secEquiv1_globalSecOfPair : ∀ {K : Type} [CommRing K] (G : GlueTwoAffineData K) (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁),
    G.secEquiv1 (HodgeComputer.CechDeRham.secRes G.sX le_top (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = ϖ₁
  secEquiv01_globalSecOfPair : ∀ {K : Type} [CommRing K] (G : GlueTwoAffineData K) (ϖ₀ : G.B₀) (ϖ₁ : G.B₁) (hϖ : G.inc₀ ϖ₀ = G.inc₁ ϖ₁),
    G.secEquiv01 (HodgeComputer.CechDeRham.secRes G.sX (le_top : G.U₀ ⊓ G.U₁ ≤ ⊤) (G.globalSecOfPair ϖ₀ ϖ₁ hϖ)) = G.inc₀ ϖ₀
  secEquivBasicOpenAway_pullback : ∀ {K : Type} [CommRing K] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (r : Γ(X, ⊤)) {V : X.Opens} (hV : IsAffineOpen V)
    {B BL : Type} [CommRing B] [CommRing BL] [Algebra K B] [Algebra K BL]
    (eV : HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] B) (incL : B →ₐ[K] BL)
    (hloc : @IsLocalization.Away B _ (eV (HodgeComputer.CechDeRham.secRes sX le_top r)) BL _ incL.toRingHom.toAlgebra)
    (x : HodgeComputer.CechDeRham.Sec sX V),
    GlueTwoAffineData.secEquivBasicOpenAway sX r hV eV incL hloc
      (HodgeComputer.CechDeRham.secPullback (f := (X.basicOpen r).ι) (sX := (X.basicOpen r).ι ≫ sX) (sY := sX) rfl
        (U := V) (V := (X.basicOpen r).ι ⁻¹ᵁ V) le_rfl x) =
      incL (eV x)
  secEquivBasicOpenAway_res : ∀ {K : Type} [CommRing K] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (r : Γ(X, ⊤)) {U V : X.Opens} (hVU : V ≤ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    {B B' BL B'L : Type} [CommRing B] [CommRing B'] [CommRing BL] [CommRing B'L]
    [Algebra K B] [Algebra K B'] [Algebra K BL] [Algebra K B'L]
    (eU : HodgeComputer.CechDeRham.Sec sX U ≃ₐ[K] B) (eV : HodgeComputer.CechDeRham.Sec sX V ≃ₐ[K] B')
    (inc : B →ₐ[K] B') (_hres : ∀ x, eV (HodgeComputer.CechDeRham.secRes sX hVU x) = inc (eU x))
    (incL : B →ₐ[K] BL) (incL' : B' →ₐ[K] B'L) (jL : BL →ₐ[K] B'L)
    (_hjL : ∀ b, jL (incL b) = incL' (inc b))
    (hlocU : @IsLocalization.Away B _ (eU (HodgeComputer.CechDeRham.secRes sX le_top r)) BL _ incL.toRingHom.toAlgebra)
    (hlocV : @IsLocalization.Away B' _ (eV (HodgeComputer.CechDeRham.secRes sX le_top r)) B'L _ incL'.toRingHom.toAlgebra)
    (x : HodgeComputer.CechDeRham.Sec ((X.basicOpen r).ι ≫ sX) ((X.basicOpen r).ι ⁻¹ᵁ U)),
    GlueTwoAffineData.secEquivBasicOpenAway sX r hV eV incL' hlocV
      (HodgeComputer.CechDeRham.secRes ((X.basicOpen r).ι ≫ sX) (fun _ hx => hVU hx) x) =
      jL (GlueTwoAffineData.secEquivBasicOpenAway sX r hU eU incL hlocU x)

end GlueTwoAffineDefs

end FptGlobalOneForm


