-- Prove2me | Definitions.hex_6b.hex_54.Def_WeilConjectures_Etale_DivisorTransport
-- name    : WeilConjectures_Etale_DivisorTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:01.336322+00:00
-- url     : https://prove2.me/theorems/6b547e59-c084-5634-9024-9add31047d86
-- title:
--   Transport of the divisor sequence along an isomorphism of curves
-- statement:
--   Let $\theta:Y'\to Y$ be an isomorphism of integral schemes (universe $0$).
--   - $\theta$ sends the generic point to the generic point; `thetaFF θ` is the induced map $K(Y)\to K(Y')$ of function fields, and $j_{Y'}$ composed with $\theta$ factors through $\operatorname{Spec}$ of it.
--   - `genMap`, `genNat`: comparison maps between base changes to the generic points; `betaGpush θ` is the induced morphism $j_*\mathbb G_{m,\eta}$ on $Y$ to $\theta_*$ of the same sheaf on $Y'$.
--   - Given structure maps $c:Y\to\operatorname{Spec}K$, $c':Y'\to\operatorname{Spec}K'$ and a field isomorphism $\rho:K\cong K'$ with $c\circ\theta$ corresponding to $c'$: `eK ρ` is the isomorphism $\operatorname{Spec}K\to\operatorname{Spec}K'$ (instance), `ptMap` transports rational points, and `betaD` is the induced morphism from the divisor sheaf of $Y$ to $\theta_*$ of the divisor sheaf of $Y'$ (fields separably closed, $c,c'$ smooth of relative dimension $1$).
--
--   **Formalization Note.** `genNat` is elaborated under `set_option maxHeartbeats 1000000`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bf.hex_52.Def_WeilConjectures_Etale_CurveGm
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of the divisor sequence along an isomorphism of curves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]

lemma theta_generic : θ (genericPoint Y') = genericPoint Y :=
  genericPoint_eq_of_isOpenImmersion θ

/-- The map of function fields induced by an isomorphism of integral schemes. -/
def thetaFF : Y.functionField ⟶ Y'.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (theta_generic θ)) ≫ θ.stalkMap (genericPoint Y')

lemma genericMap_theta : genericMap Y' ≫ θ = Spec.map (thetaFF θ) ≫ genericMap Y := by
  rw [genericMap, genericMap, ← Scheme.SpecMap_stalkMap_fromSpecStalk, thetaFF, Spec.map_comp,
    Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

/-- Comparison of the generic fibres of an étale object and of its base change along `θ`. -/
def genMap (V : Y.Etale) :
    pullback (pullback.snd (V.hom : V.left ⟶ Y) θ) (genericMap Y') ⟶
      pullback (V.hom : V.left ⟶ Y) (genericMap Y) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (thetaFF θ)) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
    erw [genericMap_theta θ]
    rfl)

lemma bc_map_snd {X Z : Scheme.{0}} (f : X ⟶ Z) {U V : Z.Etale} (h : V ⟶ U) :
    ((smallEtaleBaseChange f).map h).left ≫ pullback.snd U.hom f = pullback.snd V.hom f := by
  unfold smallEtaleBaseChange
  exact pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
lemma genMap_fst (V : Y.Etale) :
    genMap θ V ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst (V.hom : V.left ⟶ Y) θ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma genMap_snd (V : Y.Etale) :
    genMap θ V ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (thetaFF θ) :=
  pullback.lift_snd _ _ _

set_option maxHeartbeats 1000000 in

/-- The natural transformation formed by the maps `genMap`. -/
def genNat : smallEtaleBaseChange θ ⋙ smallEtaleBaseChange (genericMap Y') ⋙
      etaleToScheme (Spec Y'.functionField) ⟶
    smallEtaleBaseChange (genericMap Y) ⋙ etaleToScheme (Spec Y.functionField) where
  app V := genMap θ V
  naturality {W V} h := by
    change ((smallEtaleBaseChange (genericMap Y')).map ((smallEtaleBaseChange θ).map h)).left ≫
        genMap θ V = genMap θ W ≫ ((smallEtaleBaseChange (genericMap Y)).map h).left
    apply pullback.hom_ext
    · simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) (genMap_fst θ V)).trans ?_
      refine Eq.trans ?_ (congrArg (genMap θ W ≫ ·) (bc_map_fst (genericMap Y) h)).symm
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (bc_map_fst (genericMap Y') ((smallEtaleBaseChange θ).map h)))).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (bc_map_fst θ h))).trans ?_
      refine Eq.trans ?_ ((Category.assoc (genMap θ W) _ h.left).symm.trans
        (congrArg (· ≫ h.left) (genMap_fst θ W))).symm
      exact (Category.assoc _ _ _).symm
    · simp only [Category.assoc]
      refine (congrArg (_ ≫ ·) (genMap_snd θ V)).trans ?_
      refine Eq.trans ?_ (congrArg (genMap θ W ≫ ·) (bc_map_snd (genericMap Y) h)).symm
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (bc_map_snd (genericMap Y') ((smallEtaleBaseChange θ).map h)))).trans ?_
      exact (genMap_snd θ W).symm

/-- The morphism `j_* 𝔾_{m,η} → θ_* j'_* 𝔾_{m,η'}` induced by `θ`. -/
def betaGpush : Gpush Y ⟶ (smallEtalePushforward θ).obj (Gpush Y') :=
  ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (genNat θ)) (Scheme.Γ ⋙ unitsAb))

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))

/-- The isomorphism `Spec K → Spec K'` induced by `ρ`. -/
abbrev eK : Spec (.of K) ⟶ Spec (.of K') := Spec.map (CommRingCat.ofHom ρ.symm.toRingHom)

lemma eK_comp : eK ρ ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom) = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : ρ.symm.toRingHom.comp ρ.toRingHom = RingHom.id K := by ext; simp
  rw [this, CommRingCat.ofHom_id, Spec.map_id]

include hθc in
lemma ptMap_mem (V : Y.Etale) (l : Spec (.of K') ⟶ pullback V.hom θ)
    (hl : l ≫ pullback.snd V.hom θ ≫ c' = 𝟙 _) :
    ((eK ρ ≫ l ≫ pullback.fst V.hom θ) ≫ V.hom) ≫ c = 𝟙 _ := by
  rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition_assoc, hθc,
    ← Category.assoc l, ← Category.assoc (l ≫ _), Category.assoc l, hl, Category.id_comp, eK_comp]

/-- Transport of rational points of a base-changed étale object along `θ`. -/
def ptMap (V : Y.Etale) : (etalePt (kPts c')).obj ((smallEtaleBaseChange θ).obj V) →
    (etalePt (kPts c)).obj V :=
  fun l ↦ ⟨eK ρ ≫ l.1 ≫ pullback.fst V.hom θ, ptMap_mem θ c c' ρ hθc V l.1 (by
    have := l.2
    change (l.1 ≫ pullback.snd V.hom θ) ≫ c' = 𝟙 _ at this
    rw [Category.assoc] at this
    exact this)⟩

lemma ptMap_naturality {W V : Y.Etale} (h : W ⟶ V) (l) :
    ptMap θ c c' ρ hθc V ((etalePt (kPts c')).map ((smallEtaleBaseChange θ).map h) l) =
      (etalePt (kPts c)).map h (ptMap θ c c' ρ hθc W l) := by
  apply Subtype.ext
  change eK ρ ≫ (l.1 ≫ ((smallEtaleBaseChange θ).map h).left) ≫ pullback.fst V.hom θ =
    (eK ρ ≫ l.1 ≫ pullback.fst W.hom θ) ≫ h.left
  simp only [Category.assoc]
  exact congrArg (eK ρ ≫ l.1 ≫ ·) (bc_map_fst θ h)

lemma comp_eK : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ eK ρ = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : ρ.toRingHom.comp ρ.symm.toRingHom = RingHom.id K' := by ext; simp
  rw [this, CommRingCat.ofHom_id, Spec.map_id]

/-- `eK ρ` is an isomorphism. Registered as an instance. -/
instance instIsIsoSchemeEK : IsIso (eK ρ) := ⟨⟨_, eK_comp ρ, comp_eK ρ⟩⟩

include hθc in

lemma ptMap_mem_Dsub (V : Y.Etale) {φ : (etalePt (kPts c)).obj V → ℤ}
    (hφ : φ ∈ Cech.Dsub (etalePt (kPts c)) (qcObj Y) V) :
    φ ∘ ptMap θ c c' ρ hθc V ∈
      Cech.Dsub (etalePt (kPts c')) (qcObj Y') ((smallEtaleBaseChange θ).obj V) := by
  intro W' h' hW'
  let W'' : Y.Etale := Scheme.Etale.mk (W'.hom ≫ θ)
  have hw : (h'.left ≫ pullback.fst V.hom θ) ≫ V.hom = W'.hom ≫ θ :=
    (Category.assoc _ _ _).trans ((congrArg (h'.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ) (MorphismProperty.Over.w h'))))
  let h'' : W'' ⟶ V := MorphismProperty.Over.homMk (h'.left ≫ pullback.fst V.hom θ) hw trivial
  have hW'' : W'' ∈ qcObj Y := hW'
  let ι : (etalePt (kPts c')).obj W' → (etalePt (kPts c)).obj W'' := fun l ↦ ⟨eK ρ ≫ l.1, by
    have := l.2
    change (l.1 ≫ W'.hom) ≫ c' = 𝟙 _ at this
    change (((eK ρ ≫ l.1) ≫ W'.hom ≫ θ) ≫ c) = 𝟙 _
    rw [Category.assoc, Category.assoc, Category.assoc, hθc, ← Category.assoc l.1,
      ← Category.assoc (l.1 ≫ _), this, Category.id_comp, eK_comp]⟩
  have hι : Function.Injective ι := fun l₁ l₂ h ↦
    Subtype.ext ((cancel_epi (eK ρ)).1 (congrArg Subtype.val h))
  have key : ∀ l, ptMap θ c c' ρ hθc V ((etalePt (kPts c')).map h' l) =
      (etalePt (kPts c)).map h'' (ι l) := fun l ↦ by
    apply Subtype.ext
    change eK ρ ≫ (l.1 ≫ h'.left) ≫ pullback.fst V.hom θ = (eK ρ ≫ l.1) ≫ h'.left ≫ _
    simp only [Category.assoc]
  have hsupp : Function.support (φ ∘ ptMap θ c c' ρ hθc V ∘ (etalePt (kPts c')).map h') =
      ι ⁻¹' Function.support (φ ∘ (etalePt (kPts c)).map h'') := by
    ext l
    simp only [Function.mem_support, Function.comp_apply, Set.mem_preimage]
    rw [key]
  change (Function.support (φ ∘ ptMap θ c c' ρ hθc V ∘ (etalePt (kPts c')).map h')).Finite
  rw [hsupp]
  exact (hφ W'' h'' hW'').preimage hι.injOn

variable [IsSepClosed K] [IsSepClosed K'] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 c']

/-- The morphism from the divisor sheaf of `Y` to the pushforward of the divisor sheaf of `Y'`. -/
def betaD : Dq c ⟶ (smallEtalePushforward θ).obj (Dq c') :=
  ObjectProperty.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun s ↦ Cech.mkD (Cech.val s ∘ ptMap θ c c' ρ hθc V.unop)
            (ptMap_mem_Dsub θ c c' ρ hθc V.unop s.down.2)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      naturality := fun {V W} h ↦ by
        ext s
        apply Cech.val_injective
        funext l
        change Cech.val s ((etalePt (kPts c)).map h.unop (ptMap θ c c' ρ hθc W.unop l)) =
          Cech.val s (ptMap θ c c' ρ hθc V.unop
            ((etalePt (kPts c')).map ((smallEtaleBaseChange θ).map h.unop) l))
        rw [ptMap_naturality] }

end WeilConjectures.Etale


