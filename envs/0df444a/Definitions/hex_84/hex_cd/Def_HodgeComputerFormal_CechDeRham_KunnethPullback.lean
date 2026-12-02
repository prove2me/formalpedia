-- Prove2me | Definitions.hex_84.hex_cd.Def_HodgeComputerFormal_CechDeRham_KunnethPullback
-- name    : HodgeComputerFormal_CechDeRham_KunnethPullback
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:12:17.293177+00:00
-- url     : https://prove2.me/theorems/84cd1be6-4e7c-5811-aab8-800980237987
-- title:
--   KunnethPullback: the fibre product as Künneth product data
-- statement:
--   Product-scheme infrastructure over an arbitrary commutative ring `K`.
--
--   * `pullback_isSeparated`: the fibre product of separated `K`-schemes is separated.
--   * `KProdData.ofPullback sX sY`: the fibre product `X ×_K Y` with its two projections is
--   `KProdData` (rectangles over affine opens are affine with sections `Γ(U) ⊗_K Γ(V)`).
--   * `KProdData.restrictLeft D W`, `KProdData.restrictRight D W`: product data restricts to
--   `π₁ ⁻¹ W ≈ W ×_K Y`, resp. `π₂ ⁻¹ W ≈ X ×_K W`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/KunnethPullback.lean

import Definitions.hex_81.hex_00.Def_HodgeComputerFormal_CechDeRham_KunnethProduct
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict

/-!
# KunnethPullback: the fibre product as Künneth product data

Product-scheme infrastructure over an arbitrary commutative ring `K`.

* `pullback_isSeparated`: the fibre product of separated `K`-schemes is separated.
* `KProdData.ofPullback sX sY`: the fibre product `X ×_K Y` with its two projections is
  `KProdData` (rectangles over affine opens are affine with sections `Γ(U) ⊗_K Γ(V)`).
* `KProdData.restrictLeft D W`, `KProdData.restrictRight D W`: product data restricts to
  `π₁ ⁻¹ W ≈ W ×_K Y`, resp. `π₂ ⁻¹ W ≈ X ×_K W`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [CommRing K]

/-- The fibre product of separated `K`-schemes is separated. -/
instance pullback_isSeparated {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K)) :
    (pullback sX sY).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (pullback.fst sX sY ≫ sX)]
  infer_instance

namespace KunnethPullbackAux

/-- Pointwise form of `Scheme.Hom.appLE_comp_appLE`. -/
lemma appLE_appLE_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens)
    (V : Y.Opens) (W : X.Opens) (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (a : Γ(Z, U)) :
    (f.appLE V W e₂).hom ((g.appLE U V e₁).hom a) =
      ((f ≫ g).appLE U W (e₂.trans (f.preimage_mono e₁))).hom a := by
  rw [← Scheme.Hom.appLE_comp_appLE]
  rfl

lemma appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

lemma bijective_appLE_image {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ (f ''ᵁ V)) : Function.Bijective (f.appLE (f ''ᵁ V) V e).hom := by
  have h : f.appLE (f ''ᵁ V) V e = (f.appIso V).hom := (f.appIso_hom' V).symm
  rw [h]
  exact (f.appIso V).commRingCatIsoToRingEquiv.bijective

lemma bijective_appLE_of_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {U : Y.Opens}
    {V : X.Opens} (h : f ''ᵁ V = U) (e : V ≤ f ⁻¹ᵁ U) :
    Function.Bijective (f.appLE U V e).hom := by
  subst h
  exact bijective_appLE_image f V e

/-- Sections of `Spec.map φ ≫ hU.fromSpec` over `U`, read in `C` via `ΓSpecIso`, are `φ`. -/
lemma SpecMap_fromSpec_appLE {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {C : CommRingCat.{u}} (φ : Γ(X, U) ⟶ C) (e : ⊤ ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (Spec.map φ ≫ hU.fromSpec).appLE U ⊤ e ≫ (Scheme.ΓSpecIso C).hom = φ := by
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map φ) hU.fromSpec U ⊤ ⊤
    hU.fromSpec_preimage_self.ge le_top]
  have key : ∀ (i : op (⊤ : (Spec Γ(X, U)).Opens) ⟶ op ⊤),
      (Spec Γ(X, U)).presheaf.map i = 𝟙 _ := fun i => by
    rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]
  have h1 : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X, U)).inv := by
    simp only [Scheme.Hom.appLE]
    rw [hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp, key, Category.comp_id]
  have h2 : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [h1, h2, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

section ofPullback

variable {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
  (sY : Y ⟶ Spec (CommRingCat.of K))

/-- `hU.fromSpec`, typed with the `K`-algebra `Sec sX U` of sections. -/
def secFromSpec {U : X.Opens} (hU : IsAffineOpen U) :
    Spec (CommRingCat.of (Sec sX U)) ⟶ X :=
  hU.fromSpec

instance secFromSpec_isOpenImmersion {U : X.Opens} (hU : IsAffineOpen U) :
    IsOpenImmersion (secFromSpec sX hU) :=
  (inferInstance : IsOpenImmersion hU.fromSpec)

lemma range_secFromSpec {U : X.Opens} (hU : IsAffineOpen U) :
    Set.range (secFromSpec sX hU) = (U : Set X) :=
  hU.range_fromSpec

lemma secFromSpec_appLE_apply {U : X.Opens} (hU : IsAffineOpen U) {C : CommRingCat.{u}}
    (φ : CommRingCat.of (Sec sX U) ⟶ C) (e : ⊤ ≤ (Spec.map φ ≫ secFromSpec sX hU) ⁻¹ᵁ U)
    (a : Sec sX U) :
    (Scheme.ΓSpecIso C).hom.hom (((Spec.map φ ≫ secFromSpec sX hU).appLE U ⊤ e).hom a) =
      φ.hom a :=
  congrArg (fun h => h.hom a) (SpecMap_fromSpec_appLE hU φ e)

lemma specMap_algebraMap_eq {U : X.Opens} (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (algebraMap K (Sec sX U))) ≫ 𝟙 _ = secFromSpec sX hU ≫ sX := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec sX (isAffineOpen_top _) hU
    (le_preimage_top sX U)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  rw [Category.comp_id]
  exact h

/-- The open immersion `Spec (Γ(U) ⊗_K Γ(V)) ⟶ X ×_K Y` onto the rectangle over `U × V`. -/
def pbOpenMap {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Spec (CommRingCat.of (Sec sX U ⊗[K] Sec sY V)) ⟶ pullback sX sY :=
  (pullbackSpecIso K (Sec sX U) (Sec sY V)).inv ≫
    pullback.map _ _ sX sY (secFromSpec sX hU) (secFromSpec sY hV) (𝟙 _)
      (specMap_algebraMap_eq sX hU) (specMap_algebraMap_eq sY hV)

instance pbOpenMap_isOpenImmersion {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) : IsOpenImmersion (pbOpenMap sX sY hU hV) := by
  unfold pbOpenMap
  infer_instance

lemma pbOpenMap_opensRange {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    (pbOpenMap sX sY hU hV).opensRange =
      prodRect (pullback.fst sX sY) (pullback.snd sX sY) U V := by
  unfold pbOpenMap
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  apply Opens.ext
  rw [Scheme.Hom.coe_opensRange, Scheme.Pullback.range_map, range_secFromSpec,
    range_secFromSpec]
  rfl

lemma pbOpenMap_fst {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    pbOpenMap sX sY hU hV ≫ pullback.fst sX sY =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := K)
        (A := Sec sX U) (B := Sec sY V))) ≫ secFromSpec sX hU := by
  unfold pbOpenMap
  rw [Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]

lemma pbOpenMap_snd {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    pbOpenMap sX sY hU hV ≫ pullback.snd sX sY =
      Spec.map (CommRingCat.ofHom (R := Sec sY V) (S := Sec sX U ⊗[K] Sec sY V)
        (AlgHom.toRingHom Algebra.TensorProduct.includeRight)) ≫ secFromSpec sY hV := by
  unfold pbOpenMap
  rw [Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

lemma ofPullback_rect_bij {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    Function.Bijective (Algebra.TensorProduct.lift
      (secPullback (rfl : pullback.fst sX sY ≫ sX = _)
        (prodRect_le_fst (pullback.fst sX sY) (pullback.snd sX sY) U V))
      (secPullback (pullback.condition.symm : pullback.snd sX sY ≫ sY = _)
        (prodRect_le_snd (pullback.fst sX sY) (pullback.snd sX sY) U V))
      (fun _ _ => Commute.all _ _)) := by
  set φ := pbOpenMap sX sY hU hV with hφ
  set R := prodRect (pullback.fst sX sY) (pullback.snd sX sY) U V with hRdef
  have hR : φ ''ᵁ ⊤ = R := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact pbOpenMap_opensRange sX sY hU hV
  have hle : ⊤ ≤ φ ⁻¹ᵁ R := hR ▸ (φ.preimage_image_eq ⊤).ge
  let G : Sec (pullback.fst sX sY ≫ sX) R →+* (Sec sX U ⊗[K] Sec sY V) :=
    (φ.appLE R ⊤ hle ≫ (Scheme.ΓSpecIso _).hom).hom
  have hG : Function.Bijective G :=
    (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.bijective.comp
      (bijective_appLE_of_eq φ hR hle)
  have hfst : ∀ a : Sec sX U, G (secPullback (rfl : pullback.fst sX sY ≫ sX = _)
      (prodRect_le_fst (pullback.fst sX sY) (pullback.snd sX sY) U V) a) = a ⊗ₜ 1 := by
    intro a
    have e1 := appLE_appLE_apply φ (pullback.fst sX sY) U R ⊤
      (prodRect_le_fst (pullback.fst sX sY) (pullback.snd sX sY) U V) hle a
    have e2 := appLE_eq_of_eq (pbOpenMap_fst sX sY hU hV) U ⊤
      (hle.trans (φ.preimage_mono
        (prodRect_le_fst (pullback.fst sX sY) (pullback.snd sX sY) U V)))
    exact (congrArg (Scheme.ΓSpecIso _).hom.hom (e1.trans (congrArg (fun h => h.hom a) e2))).trans
      (secFromSpec_appLE_apply sX hU _ _ a)
  have hsnd : ∀ b : Sec sY V, G (secPullback
      (pullback.condition.symm : pullback.snd sX sY ≫ sY = _)
      (prodRect_le_snd (pullback.fst sX sY) (pullback.snd sX sY) U V) b) = 1 ⊗ₜ b := by
    intro b
    have e1 := appLE_appLE_apply φ (pullback.snd sX sY) V R ⊤
      (prodRect_le_snd (pullback.fst sX sY) (pullback.snd sX sY) U V) hle b
    have e2 := appLE_eq_of_eq (pbOpenMap_snd sX sY hU hV) V ⊤
      (hle.trans (φ.preimage_mono
        (prodRect_le_snd (pullback.fst sX sY) (pullback.snd sX sY) U V)))
    exact (congrArg (Scheme.ΓSpecIso _).hom.hom (e1.trans (congrArg (fun h => h.hom b) e2))).trans
      (secFromSpec_appLE_apply sY hV _ _ b)
  have hinv : ∀ x, G (Algebra.TensorProduct.lift
      (secPullback (rfl : pullback.fst sX sY ≫ sX = _)
        (prodRect_le_fst (pullback.fst sX sY) (pullback.snd sX sY) U V))
      (secPullback (pullback.condition.symm : pullback.snd sX sY ≫ sY = _)
        (prodRect_le_snd (pullback.fst sX sY) (pullback.snd sX sY) U V))
      (fun _ _ => Commute.all _ _) x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul, map_mul, hfst, hsnd,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact ⟨fun x y h => by rw [← hinv x, ← hinv y, h], fun y => ⟨G y, hG.1 (hinv (G y))⟩⟩

end ofPullback

end KunnethPullbackAux

open KunnethPullbackAux in
/-- The fibre product `X ×_K Y` with its two projections is Künneth product data. -/
def KProdData.ofPullback {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (sY : Y ⟶ Spec (CommRingCat.of K)) : KProdData sX sY (pullback.fst sX sY ≫ sX) where
  π₁ := pullback.fst sX sY
  π₂ := pullback.snd sX sY
  h₁ := rfl
  h₂ := pullback.condition.symm
  rect_affine hU hV := pbOpenMap_opensRange sX sY hU hV ▸ isAffineOpen_opensRange _
  rect_bij hU hV := ofPullback_rect_bij sX sY hU hV

lemma KProdData.ofPullback_π₁ {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (sY : Y ⟶ Spec (CommRingCat.of K)) : (KProdData.ofPullback sX sY).π₁ = pullback.fst sX sY :=
  rfl

lemma KProdData.ofPullback_π₂ {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (sY : Y ⟶ Spec (CommRingCat.of K)) : (KProdData.ofPullback sX sY).π₂ = pullback.snd sX sY :=
  rfl

namespace KunnethPullbackAux

/-- Transfer of bijectivity of `Γ(U) ⊗ Γ(V) → Γ(R)` along algebra isomorphisms of the factors
and a bijective map of the targets. -/
lemma tensor_lift_bijective_transfer {A A' B B' C C' : Type u} [CommRing A] [CommRing A']
    [CommRing B] [CommRing B'] [CommRing C] [CommRing C'] [Algebra K A] [Algebra K A']
    [Algebra K B] [Algebra K B'] [Algebra K C] [Algebra K C']
    (f : A ⊗[K] B →ₐ[K] C) (f' : A' ⊗[K] B' →ₐ[K] C') (eA : A ≃ₐ[K] A') (eB : B ≃ₐ[K] B')
    (g : C →ₐ[K] C') (hg : Function.Bijective g)
    (hcomm : ∀ a b, f' (eA a ⊗ₜ eB b) = g (f (a ⊗ₜ b))) (hf : Function.Bijective f) :
    Function.Bijective f' := by
  have h : f'.comp (Algebra.TensorProduct.congr eA eB).toAlgHom = g.comp f := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change f' ((Algebra.TensorProduct.congr eA eB) (a ⊗ₜ b)) = g (f (a ⊗ₜ b))
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    exact hcomm a b
  have h2 : ⇑f' ∘ ⇑(Algebra.TensorProduct.congr eA eB) = ⇑g ∘ ⇑f := by
    funext x
    exact DFunLike.congr_fun h x
  exact (Function.Bijective.of_comp_iff f' (Algebra.TensorProduct.congr eA eB).bijective).mp
    (h2 ▸ hg.comp hf)

/-- Sections over `f ''ᵁ U` and over `U` agree along an open immersion `f`, as `K`-algebras. -/
def secOpenEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (sY : Y ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :
    Sec sY (f ''ᵁ U) ≃ₐ[K] Sec (f ≫ sY) U :=
  AlgEquiv.ofBijective (secPullback (f := f) rfl (f.preimage_image_eq U).ge)
    (bijective_appLE_image f U _)

section restrict

variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

lemma restrictLeft_rect_eq (D : KProdData sX sY sP) (W : X.Opens) (U : W.toScheme.Opens)
    (V : Y.Opens) :
    prodRect (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V =
      (D.π₁ ⁻¹ᵁ W).ι ⁻¹ᵁ prodRect D.π₁ D.π₂ (W.ι ''ᵁ U) V := by
  have h1 : (D.π₁ ∣_ W) ⁻¹ᵁ U = (D.π₁ ⁻¹ᵁ W).ι ⁻¹ᵁ D.π₁ ⁻¹ᵁ (W.ι ''ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage,
      W.ι.preimage_image_eq]
  rw [prodRect, prodRect, h1]
  rfl

lemma restrictLeft_rect_image (D : KProdData sX sY sP) (W : X.Opens) (U : W.toScheme.Opens)
    (V : Y.Opens) :
    (D.π₁ ⁻¹ᵁ W).ι ''ᵁ prodRect (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V =
      prodRect D.π₁ D.π₂ (W.ι ''ᵁ U) V := by
  have hle : prodRect D.π₁ D.π₂ (W.ι ''ᵁ U) V ≤ (D.π₁ ⁻¹ᵁ W).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact (prodRect_le_fst _ _ _ _).trans
      (D.π₁.preimage_mono ((W.ι.image_le_opensRange U).trans_eq W.opensRange_ι))
  rw [restrictLeft_rect_eq, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]

lemma restrictRight_rect_eq (D : KProdData sX sY sP) (W : Y.Opens) (U : X.Opens)
    (V : W.toScheme.Opens) :
    prodRect ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V =
      (D.π₂ ⁻¹ᵁ W).ι ⁻¹ᵁ prodRect D.π₁ D.π₂ U (W.ι ''ᵁ V) := by
  have h1 : (D.π₂ ∣_ W) ⁻¹ᵁ V = (D.π₂ ⁻¹ᵁ W).ι ⁻¹ᵁ D.π₂ ⁻¹ᵁ (W.ι ''ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← morphismRestrict_ι, Scheme.Hom.comp_preimage,
      W.ι.preimage_image_eq]
  rw [prodRect, prodRect, h1]
  rfl

lemma restrictRight_rect_image (D : KProdData sX sY sP) (W : Y.Opens) (U : X.Opens)
    (V : W.toScheme.Opens) :
    (D.π₂ ⁻¹ᵁ W).ι ''ᵁ prodRect ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V =
      prodRect D.π₁ D.π₂ U (W.ι ''ᵁ V) := by
  have hle : prodRect D.π₁ D.π₂ U (W.ι ''ᵁ V) ≤ (D.π₂ ⁻¹ᵁ W).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact (prodRect_le_snd _ _ _ _).trans
      (D.π₂.preimage_mono ((W.ι.image_le_opensRange V).trans_eq W.opensRange_ι))
  rw [restrictRight_rect_eq, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]

lemma restrictLeft_h₁ (D : KProdData sX sY sP) (W : X.Opens) :
    D.π₁ ∣_ W ≫ W.ι ≫ sX = (D.π₁ ⁻¹ᵁ W).ι ≫ sP := by
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, D.h₁]

lemma restrictLeft_h₂ (D : KProdData sX sY sP) (W : X.Opens) :
    ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) ≫ sY = (D.π₁ ⁻¹ᵁ W).ι ≫ sP := by
  rw [Category.assoc, D.h₂]

lemma restrictRight_h₁ (D : KProdData sX sY sP) (W : Y.Opens) :
    ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) ≫ sX = (D.π₂ ⁻¹ᵁ W).ι ≫ sP := by
  rw [Category.assoc, D.h₁]

lemma restrictRight_h₂ (D : KProdData sX sY sP) (W : Y.Opens) :
    D.π₂ ∣_ W ≫ W.ι ≫ sY = (D.π₂ ⁻¹ᵁ W).ι ≫ sP := by
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, D.h₂]

lemma restrictLeft_rect_affine (D : KProdData sX sY sP) (W : X.Opens) {U : W.toScheme.Opens}
    {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (prodRect (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V) := by
  rw [← (D.π₁ ⁻¹ᵁ W).ι.isAffineOpen_iff_of_isOpenImmersion, restrictLeft_rect_image]
  exact D.rect_affine (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hU) hV

lemma restrictRight_rect_affine (D : KProdData sX sY sP) (W : Y.Opens) {U : X.Opens}
    {V : W.toScheme.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (prodRect ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V) := by
  rw [← (D.π₂ ⁻¹ᵁ W).ι.isAffineOpen_iff_of_isOpenImmersion, restrictRight_rect_image]
  exact D.rect_affine hU (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hV)

lemma restrictLeft_rect_bij (D : KProdData sX sY sP) (W : X.Opens) {U : W.toScheme.Opens}
    {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Function.Bijective (Algebra.TensorProduct.lift
      (secPullback (restrictLeft_h₁ D W)
        (prodRect_le_fst (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V))
      (secPullback (restrictLeft_h₂ D W)
        (prodRect_le_snd (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V))
      (fun _ _ => Commute.all _ _)) := by
  refine tensor_lift_bijective_transfer _ _ (secOpenEquiv W.ι sX U) AlgEquiv.refl
    (secPullback (f := (D.π₁ ⁻¹ᵁ W).ι) rfl (restrictLeft_rect_eq D W U V).le)
    (bijective_appLE_of_eq _ (restrictLeft_rect_image D W U V) _) ?_
    (D.rect_bij (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hU) hV)
  intro a b
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_mul]
  congr 1
  · have key : ∀ a : Γ(X, W.ι ''ᵁ U),
        ((D.π₁ ∣_ W).appLE U (prodRect (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V)
          (prodRect_le_fst _ _ U V)).hom
          ((W.ι.appLE (W.ι ''ᵁ U) U (W.ι.preimage_image_eq U).ge).hom a) =
        ((D.π₁ ⁻¹ᵁ W).ι.appLE (prodRect D.π₁ D.π₂ (W.ι ''ᵁ U) V)
          (prodRect (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V)
          (restrictLeft_rect_eq D W U V).le).hom
          ((D.π₁.appLE (W.ι ''ᵁ U) (prodRect D.π₁ D.π₂ (W.ι ''ᵁ U) V)
            (prodRect_le_fst _ _ _ V)).hom a) := by
      intro a
      rw [appLE_appLE_apply, appLE_appLE_apply, appLE_eq_of_eq (morphismRestrict_ι D.π₁ W)]
    exact key a
  · have key : ∀ b : Γ(Y, V),
        (((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂).appLE V
          (prodRect (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V)
          (prodRect_le_snd _ _ U V)).hom b =
        ((D.π₁ ⁻¹ᵁ W).ι.appLE (prodRect D.π₁ D.π₂ (W.ι ''ᵁ U) V)
          (prodRect (D.π₁ ∣_ W) ((D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂) U V)
          (restrictLeft_rect_eq D W U V).le).hom
          ((D.π₂.appLE V (prodRect D.π₁ D.π₂ (W.ι ''ᵁ U) V)
            (prodRect_le_snd _ _ _ V)).hom b) := by
      intro b
      rw [appLE_appLE_apply]
    exact key b

lemma restrictRight_rect_bij (D : KProdData sX sY sP) (W : Y.Opens) {U : X.Opens}
    {V : W.toScheme.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Function.Bijective (Algebra.TensorProduct.lift
      (secPullback (restrictRight_h₁ D W)
        (prodRect_le_fst ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V))
      (secPullback (restrictRight_h₂ D W)
        (prodRect_le_snd ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V))
      (fun _ _ => Commute.all _ _)) := by
  refine tensor_lift_bijective_transfer _ _ AlgEquiv.refl (secOpenEquiv W.ι sY V)
    (secPullback (f := (D.π₂ ⁻¹ᵁ W).ι) rfl (restrictRight_rect_eq D W U V).le)
    (bijective_appLE_of_eq _ (restrictRight_rect_image D W U V) _) ?_
    (D.rect_bij hU (W.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hV))
  intro a b
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_mul]
  congr 1
  · have key : ∀ a : Γ(X, U),
        (((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁).appLE U
          (prodRect ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V)
          (prodRect_le_fst _ _ U V)).hom a =
        ((D.π₂ ⁻¹ᵁ W).ι.appLE (prodRect D.π₁ D.π₂ U (W.ι ''ᵁ V))
          (prodRect ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V)
          (restrictRight_rect_eq D W U V).le).hom
          ((D.π₁.appLE U (prodRect D.π₁ D.π₂ U (W.ι ''ᵁ V))
            (prodRect_le_fst _ _ U _)).hom a) := by
      intro a
      rw [appLE_appLE_apply]
    exact key a
  · have key : ∀ b : Γ(Y, W.ι ''ᵁ V),
        ((D.π₂ ∣_ W).appLE V (prodRect ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V)
          (prodRect_le_snd _ _ U V)).hom
          ((W.ι.appLE (W.ι ''ᵁ V) V (W.ι.preimage_image_eq V).ge).hom b) =
        ((D.π₂ ⁻¹ᵁ W).ι.appLE (prodRect D.π₁ D.π₂ U (W.ι ''ᵁ V))
          (prodRect ((D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁) (D.π₂ ∣_ W) U V)
          (restrictRight_rect_eq D W U V).le).hom
          ((D.π₂.appLE (W.ι ''ᵁ V) (prodRect D.π₁ D.π₂ U (W.ι ''ᵁ V))
            (prodRect_le_snd _ _ U _)).hom b) := by
      intro b
      rw [appLE_appLE_apply, appLE_appLE_apply, appLE_eq_of_eq (morphismRestrict_ι D.π₂ W)]
    exact key b

end restrict

end KunnethPullbackAux

namespace KProdData

open KunnethPullbackAux

variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Restriction of product data to `π₁ ⁻¹ W ≈ W ×_K Y` for an open `W ⊆ X`. -/
def restrictLeft (D : KProdData sX sY sP) (W : X.Opens) :
    KProdData (W.ι ≫ sX) sY ((D.π₁ ⁻¹ᵁ W).ι ≫ sP) where
  π₁ := D.π₁ ∣_ W
  π₂ := (D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂
  h₁ := restrictLeft_h₁ D W
  h₂ := restrictLeft_h₂ D W
  rect_affine hU hV := restrictLeft_rect_affine D W hU hV
  rect_bij hU hV := restrictLeft_rect_bij D W hU hV

lemma restrictLeft_π₁ (D : KProdData sX sY sP) (W : X.Opens) :
    (D.restrictLeft W).π₁ = D.π₁ ∣_ W :=
  rfl

lemma restrictLeft_π₂ (D : KProdData sX sY sP) (W : X.Opens) :
    (D.restrictLeft W).π₂ = (D.π₁ ⁻¹ᵁ W).ι ≫ D.π₂ :=
  rfl

lemma restrictLeft_π₁_ι (D : KProdData sX sY sP) (W : X.Opens) :
    (D.restrictLeft W).π₁ ≫ W.ι = (D.π₁ ⁻¹ᵁ W).ι ≫ D.π₁ :=
  morphismRestrict_ι D.π₁ W

/-- Restriction of product data to `π₂ ⁻¹ W ≈ X ×_K W` for an open `W ⊆ Y`. -/
def restrictRight (D : KProdData sX sY sP) (W : Y.Opens) :
    KProdData sX (W.ι ≫ sY) ((D.π₂ ⁻¹ᵁ W).ι ≫ sP) where
  π₁ := (D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁
  π₂ := D.π₂ ∣_ W
  h₁ := restrictRight_h₁ D W
  h₂ := restrictRight_h₂ D W
  rect_affine hU hV := restrictRight_rect_affine D W hU hV
  rect_bij hU hV := restrictRight_rect_bij D W hU hV

lemma restrictRight_π₁ (D : KProdData sX sY sP) (W : Y.Opens) :
    (D.restrictRight W).π₁ = (D.π₂ ⁻¹ᵁ W).ι ≫ D.π₁ :=
  rfl

lemma restrictRight_π₂ (D : KProdData sX sY sP) (W : Y.Opens) :
    (D.restrictRight W).π₂ = D.π₂ ∣_ W :=
  rfl

lemma restrictRight_π₂_ι (D : KProdData sX sY sP) (W : Y.Opens) :
    (D.restrictRight W).π₂ ≫ W.ι = (D.π₂ ⁻¹ᵁ W).ι ≫ D.π₂ :=
  morphismRestrict_ι D.π₂ W

end KProdData

end HodgeComputer.CechDeRham


