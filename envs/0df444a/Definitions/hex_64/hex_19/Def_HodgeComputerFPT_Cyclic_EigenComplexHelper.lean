-- Prove2me | Definitions.hex_64.hex_19.Def_HodgeComputerFPT_Cyclic_EigenComplexHelper
-- name    : HodgeComputerFPT_Cyclic_EigenComplexHelper
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:11:48.812962+00:00
-- url     : https://prove2.me/theorems/6419aa6a-038c-5c90-b6db-ab9eb0753e22
-- title:
--   HodgeComputer definitions: Cyclic EigenComplexHelper
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_EigenComplexHelper` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_28.hex_d7.Def_HodgeComputerFPT_Cyclic_AlgebraAPI
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section EigenComplexHelperSec

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
private lemma secPullback_comp {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) :
    (secPullback hf hUV).comp (secPullback hg hVW) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans (Scheme.Hom.preimage_mono f hVW)) := by
  ext x
  have h : g.appLE W V hVW ≫ f.appLE V U hUV =
      (f ≫ g).appLE W U (hUV.trans (Scheme.Hom.preimage_mono f hVW)) :=
    Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, U) => φ.hom x) h

omit [CharZero K] in
private lemma secRes_comp_secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : X.Opens} {V : Y.Opens} (hU : U' ≤ U) (hUV : U ≤ f ⁻¹ᵁ V) :
    (secRes sX hU).comp (secPullback hf hUV) = secPullback hf (hU.trans hUV) := by
  ext x
  change (f.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op).hom x =
    (f.appLE V U' (hU.trans hUV)).hom x
  rw [Scheme.Hom.appLE_map]

omit [CharZero K] in
private lemma secPullback_comp_secRes {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : X.Opens} {V V' : Y.Opens} (hV : V' ≤ V) (hUV : U ≤ f ⁻¹ᵁ V') :
    (secPullback hf hUV).comp (secRes sY hV) =
      secPullback hf (hUV.trans (Scheme.Hom.preimage_mono f hV)) := by
  ext x
  change (Y.presheaf.map (homOfLE hV).op ≫ f.appLE V' U hUV).hom x =
    (f.appLE V U (hUV.trans (Scheme.Hom.preimage_mono f hV))).hom x
  rw [Scheme.Hom.map_appLE]

omit [CharZero K] in
private lemma secPullback_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) (hle : U ≤ 𝟙 X ⁻¹ᵁ U) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) hle = AlgHom.id K (Sec sX U) := by
  ext x
  have hhom : (homOfLE hle : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE hle : U ⟶ U).op).hom x = x
  rw [hhom, op_id, X.presheaf.map_id, Category.id_comp]; rfl

lemma eigenOpensInter_le_preimage {X Y : Scheme.{u}} (U : FinAffineCover X) (V : FinAffineCover Y)
    (f : X ⟶ Y) (ρ : Fin U.m → Fin V.m) (hρ : ∀ i : Fin U.m, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    {q : ℕ} (α : Fin (q + 1) → Fin U.m) : U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) := by
  intro x hx
  rw [Scheme.Hom.mem_preimage]
  simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
  intro k
  exact hρ (α k) (hx k)

omit [CharZero K] in
private lemma kChainMap_isQuasiIso_of_bijective {C D : KComplex.{u, u} K}
    (φ : KChainMap C D) (hbij : ∀ n : ℤ, Function.Bijective (φ.f n)) :
    φ.IsQuasiIso := by
  let e : ∀ n : ℤ, C.obj n ≃ₗ[K] D.obj n := fun n => LinearEquiv.ofBijective (φ.f n) (hbij n)
  let ψ : KChainMap D C :=
    { f := fun n => (e n).symm.toLinearMap
      comm := fun n => LinearMap.ext fun y => (e (n + 1)).injective (by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        have h1 : (e (n + 1)) (C.d n ((e n).symm y)) = D.d n ((e n) ((e n).symm y)) :=
          (LinearMap.congr_fun (φ.comm n) ((e n).symm y)).symm
        rw [h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]) }
  have hba : ψ.comp φ = KChainMap.id C := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun x => (e n).symm_apply_apply x
  have hab : φ.comp ψ = KChainMap.id D := by
    apply KChainMap.ext; intro n; exact LinearMap.ext fun y => (e n).apply_symm_apply y
  intro n
  refine ⟨fun x y hxy => ?_, fun z => ⟨ψ.mapH n z, ?_⟩⟩
  · have hx := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm x
    have hy := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm y
    rw [hba, KChainMap.mapH_id, LinearMap.id_apply] at hx hy
    exact hx.symm.trans ((congrArg (ψ.mapH n) hxy).trans hy)
  · have hz := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ n).symm z
    rw [hab, KChainMap.mapH_id, LinearMap.id_apply] at hz; exact hz

abbrev deRhamEigenSub {A : Type u} [CommRing A] [Algebra K A] (ω : A →ₐ[K] A) (μ : K) (p : ℕ) :
    Submodule K (deRhamModule K A p) :=
  LinearMap.ker (deRhamMap ω p - μ • LinearMap.id)

omit [CharZero K] in
lemma mem_deRhamEigenSub_iff {A : Type u} [CommRing A] [Algebra K A] (ω : A →ₐ[K] A) (μ : K) (p : ℕ)
    (x : deRhamModule K A p) :
    x ∈ deRhamEigenSub ω μ p ↔ deRhamMap ω p x = μ • x := by
  simp only [deRhamEigenSub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

def deRhamEigenKComplex {A : Type u} [CommRing A] [Algebra K A] (ω : A →ₐ[K] A) (μ : K) :
    KComplex.{u, u} K :=
  KComplex.ofNat (fun p => deRhamEigenSub ω μ p)
    (fun p =>
      { toFun := fun x => ⟨deRhamDiff K A p x.1, (mem_deRhamEigenSub_iff ω μ (p + 1) _).mpr (by
          rw [deRhamMap_diff, (mem_deRhamEigenSub_iff ω μ p x.1).mp x.2, map_smul])⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) })
    (fun p => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (deRhamDiff_comp_eq_zero K A p) x.1))

def deRhamEigenKComplexMap {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {ωA : A →ₐ[K] A} {ωB : B →ₐ[K] B} (f : A →ₐ[K] B) (hcomm : ωB.comp f = f.comp ωA) (μ : K) :
    KChainMap (deRhamEigenKComplex ωA μ) (deRhamEigenKComplex ωB μ) where
  f n := match n with
    | Int.ofNat p =>
      { toFun := fun x => ⟨deRhamMap f p x.1, (mem_deRhamEigenSub_iff ωB μ p _).mpr (by
          rw [← LinearMap.comp_apply, ← deRhamMap_comp, hcomm, deRhamMap_comp, LinearMap.comp_apply,
              (mem_deRhamEigenSub_iff ωA μ p x.1).mp x.2, map_smul])⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => LinearMap.ext fun x => Subtype.ext (deRhamMap_diff f p x.1).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (map_zero (deRhamMap f 0)).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

omit [CharZero K] in
lemma deRhamEigenKComplexMap_isQuasiIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {ωA : A →ₐ[K] A} {ωB : B →ₐ[K] B}
    (f : A →ₐ[K] B) (hcomm : ωB.comp f = f.comp ωA) (μ : K)
    (hchain : (deRhamComplexMap ωB).comp (deRhamComplexMap f) = (deRhamComplexMap f).comp (deRhamComplexMap ωA))
    (hqis : (eigenChainMap (ωC := deRhamComplexMap ωA) (ωD := deRhamComplexMap ωB)
      (deRhamComplexMap f) hchain μ).IsQuasiIso) :
    (deRhamEigenKComplexMap f hcomm μ).IsQuasiIso := by
  let isoA : KChainMap (deRhamEigenKComplex ωA μ) (eigenComplex (deRhamComplex K A) (deRhamComplexMap ωA) μ) :=
    { f := fun n => match n with
        | Int.ofNat p => { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => Subtype.ext rfl, map_smul' := fun _ _ => Subtype.ext rfl }
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat p => LinearMap.ext fun _ => Subtype.ext rfl
        | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext rfl
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => Subtype.ext rfl }
  let isoB : KChainMap (eigenComplex (deRhamComplex K B) (deRhamComplexMap ωB) μ) (deRhamEigenKComplex ωB μ) :=
    { f := fun n => match n with
        | Int.ofNat p => { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => Subtype.ext rfl, map_smul' := fun _ _ => Subtype.ext rfl }
        | Int.negSucc _ => 0
      comm := fun n => match n with
        | Int.ofNat p => LinearMap.ext fun _ => Subtype.ext rfl
        | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext rfl
        | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }
  have hA : isoA.IsQuasiIso := kChainMap_isQuasiIso_of_bijective isoA fun n => by
    cases n with
    | negSucc _ =>
      refine ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
        fun y => ⟨PUnit.unit, Subtype.ext (show (_ : PUnit) = (y.1 : PUnit) from rfl)⟩⟩
    | ofNat p => exact ⟨fun x y hxy => Subtype.ext (congrArg Subtype.val hxy), fun y => ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩⟩
  have hB : isoB.IsQuasiIso := kChainMap_isQuasiIso_of_bijective isoB fun n => by
    cases n with
    | negSucc _ =>
      refine ⟨fun x y _ => Subtype.ext (show (x.1 : PUnit) = (y.1 : PUnit) from rfl),
        fun y => ⟨0, show (_ : PUnit) = (y : PUnit) from rfl⟩⟩
    | ofNat p => exact ⟨fun x y hxy => Subtype.ext (congrArg Subtype.val hxy), fun y => ⟨⟨y.1, y.2⟩, Subtype.ext rfl⟩⟩
  have hfact : deRhamEigenKComplexMap f hcomm μ =
      (isoB.comp (eigenChainMap (ωC := deRhamComplexMap ωA) (ωD := deRhamComplexMap ωB) (deRhamComplexMap f) hchain μ)).comp isoA := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p => exact LinearMap.ext fun _ => Subtype.ext (by rfl)
  rw [hfact]
  exact (hB.comp hqis).comp hA

omit [CharZero K] in
lemma eigenCechBicomplex_dV_mem {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {ωY : Y ⟶ Y} (hωYs : ωY ≫ sY = sY) (U : FinAffineCover Y) {m : ℕ}
    (ρ : Fin m → Fin U.m) (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i) (μ : K)
    (p q : ℕ)
    (c : ∀ β : Fin (q + 1) → Fin m,
      deRhamEigenSub (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ β))) μ p)
    (α : Fin (q + 2) → Fin m) :
    (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sY (opensInter_le_face U.open_ (ρ ∘ α) k) p (c (α ∘ k.succAbove)).1) ∈
      deRhamEigenSub (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ p := by
  refine (mem_deRhamEigenSub_iff _ μ p _).mpr ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, smul_comm μ ((-1 : ℤ) ^ k.1)]
  congr 1
  have h := (mem_deRhamEigenSub_iff _ μ p (c (α ∘ k.succAbove)).1).mp (c (α ∘ k.succAbove)).2
  have hres_comm : (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ α))).comp
      (secRes sY (opensInter_le_face U.open_ (ρ ∘ α) k)) =
      (secRes sY (opensInter_le_face U.open_ (ρ ∘ α) k)).comp
        (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ (α ∘ k.succAbove)))) := by
    rw [secPullback_comp_secRes, secRes_comp_secPullback]
  change deRhamMap _ p (deRhamMap (secRes sY _) p (c (α ∘ k.succAbove)).1) = _
  rw [← LinearMap.comp_apply, ← deRhamMap_comp, hres_comm, deRhamMap_comp, LinearMap.comp_apply,
      h, map_smul]

def eigenCechBicomplex_dH {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {ωY : Y ⟶ Y} (hωYs : ωY ≫ sY = sY) (U : FinAffineCover Y) {m : ℕ}
    (ρ : Fin m → Fin U.m) (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i) (μ : K)
    (p q : ℕ) :
    (∀ α : Fin (q + 1) → Fin m,
      deRhamEigenSub (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ p) →ₗ[K]
    (∀ α : Fin (q + 1) → Fin m,
      deRhamEigenSub (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ (p + 1)) where
  toFun c α := ⟨deRhamDiff K _ p (c α).1, (mem_deRhamEigenSub_iff _ μ (p + 1) _).mpr (by
      rw [deRhamMap_diff, (mem_deRhamEigenSub_iff _ μ p (c α).1).mp (c α).2, map_smul])⟩
  map_add' _ _ := by funext α; exact Subtype.ext (map_add _ _ _)
  map_smul' _ _ := by funext α; exact Subtype.ext (map_smul _ _ _)

def eigenCechBicomplex_dV {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {ωY : Y ⟶ Y} (hωYs : ωY ≫ sY = sY) (U : FinAffineCover Y) {m : ℕ}
    (ρ : Fin m → Fin U.m) (hωY : ∀ i : Fin U.m, U.open_ i ≤ ωY ⁻¹ᵁ U.open_ i) (μ : K)
    (p q : ℕ) :
    (∀ α : Fin (q + 1) → Fin m,
      deRhamEigenSub (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ p) →ₗ[K]
    (∀ α : Fin (q + 2) → Fin m,
      deRhamEigenSub (secPullback hωYs (eigenOpensInter_le_preimage U U ωY id hωY (ρ ∘ α))) μ p) where
  toFun c α := ⟨∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sY (opensInter_le_face U.open_ (ρ ∘ α) k) p (c (α ∘ k.succAbove)).1,
      eigenCechBicomplex_dV_mem hωYs U ρ hωY μ p q c α⟩
  map_add' a b := by
    funext α; apply Subtype.ext
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p ((a (α ∘ k.succAbove)).1 + (b (α ∘ k.succAbove)).1) =
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p (a (α ∘ k.succAbove)).1) +
      (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p (b (α ∘ k.succAbove)).1)
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    funext α; apply Subtype.ext
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p (r • (a (α ∘ k.succAbove)).1) =
      r • ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 • deRhamSecRes sY _ p (a (α ∘ k.succAbove)).1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm r]

end EigenComplexHelperSec

end FptCyclicHomotopy


