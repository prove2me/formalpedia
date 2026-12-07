-- Prove2me | Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections
-- name    : WeilConjectures_Etale_HenselianLocallyConstantSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:06.372035+00:00
-- url     : https://prove2.me/theorems/e05dc485-99c7-5128-9854-b8c0f9123609
-- title:
--   Locally constant functions and restriction maps of constant sheaves
-- statement:
--   - `lcComap M s`: pullback of locally constant $M$-valued functions along a morphism of schemes $s$; functorial, bijective for isomorphisms and stable under composition of bijections.
--   - `specAlg A B`: $\operatorname{Spec}B\to\operatorname{Spec}A$ for an $A$-algebra $B$.
--   - `constAdjU Y`: the constant-sheaf adjunction on $Y_{ét}$; compatibility of its unit with base change.
--   - `lcRestr g M`: for $g:Y'\to Y$, the restriction $\mathcal{LC}_M\to g_*\mathcal{LC}_M$; `lcRestrFlat g M`: its adjoint $g^{*}\mathcal{LC}_M\to\mathcal{LC}_M$, an isomorphism (instance), compatible with the identification of constant sheaves and locally constant functions.
--   - `unitTop I F`: the unit map $F(\operatorname{Spec}A)\to(i^{*}F)(\operatorname{Spec}A/I)$ on global sections, $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_ca.hex_a3.Def_WeilConjectures_Etale_HenselianLocConst
import Definitions.hex_7a.hex_17.Def_WeilConjectures_Etale_HenselianSpecSections
import Definitions.hex_d9.hex_a3.Def_WeilConjectures_Etale_KummerTower
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally constant functions and restriction maps of constant sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u v

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section LC

variable (M : Type v)

/-- Pullback of locally constant functions along a morphism of schemes. -/
abbrev lcComap {S T : Scheme.{u}} (s : S ⟶ T) : LocallyConstant T M → LocallyConstant S M :=
  fun f ↦ f.comap s.base.hom

lemma lcComap_comp {S T W : Scheme.{u}} (s : S ⟶ T) (t : T ⟶ W) (f : LocallyConstant W M) :
    lcComap M (s ≫ t) f = lcComap M s (lcComap M t f) := by
  ext x
  rfl

lemma lcComap_id (S : Scheme.{u}) (f : LocallyConstant S M) : lcComap M (𝟙 S) f = f := by
  ext x
  rfl

lemma bijective_lcComap_comp {S T W : Scheme.{u}} {s : S ⟶ T} {t : T ⟶ W}
    (hs : Function.Bijective (lcComap M s)) (ht : Function.Bijective (lcComap M t)) :
    Function.Bijective (lcComap M (s ≫ t)) := by
  have : lcComap M (s ≫ t) = lcComap M s ∘ lcComap M t := funext (lcComap_comp M s t)
  rw [this]
  exact hs.comp ht

lemma bijective_lcComap_of_isIso {S T : Scheme.{u}} (s : S ⟶ T) [IsIso s] :
    Function.Bijective (lcComap M s) := by
  refine Function.bijective_iff_has_inverse.2 ⟨lcComap M (inv s), fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [← lcComap_comp, IsIso.inv_hom_id, lcComap_id]
  · rw [← lcComap_comp, IsIso.hom_inv_id, lcComap_id]

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A)

/-- The morphism `Spec B → Spec A` of an `A`-algebra. -/
abbrev specAlg (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

end LC

section Restr

open private smallEtalePullbackConstantAdjunction from Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback

variable {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (M : Ab.{u + 1})

/-- The constant-sheaf adjunction on the small étale site. -/
abbrev constAdjU (Y : Scheme.{u}) :=
  constantSheafAdj (smallEtaleSiteTopology Y) Ab.{u + 1} terminalIsTerminal

theorem betaConst_unitU :
    (constAdjU Y).homEquiv M _ (betaConst g M) ≫
        (smallEtalePushforwardTerminalSectionsIso g).hom.app (const Y' M) =
      (constAdjU Y').unit.app M := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app (smallEtalePullbackConstantAdjunction g)
    (constAdjU Y') M
  change (smallEtalePullbackConstantAdjunction g).homEquiv _ _ (constIso g M).hom = _ at h
  rw [← h]
  unfold smallEtalePullbackConstantAdjunction
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  rfl

lemma constAdjU_homEquiv_apply {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X)
    (f : const X M ⟶ F) (k : M) :
    (constAdjU X).homEquiv M F f k = f.hom.app (op (⊤_ _))
      ((toSheafify (smallEtaleSiteTopology X) ((Functor.const _).obj M)).app (op (⊤_ _)) k) := by
  rw [Adjunction.homEquiv_unit]
  rfl

lemma bc_map_fstU {U V : Y.Etale} (h : V ⟶ U) :
    ((smallEtaleBaseChange g).map h).left ≫ pullback.fst U.hom g =
      pullback.fst V.hom g ≫ h.left := by
  unfold smallEtaleBaseChange
  exact pullback.lift_fst _ _ _

/-- Restriction of locally constant functions as a map to a pushforward. -/
def lcRestr : LocConstU.LC (X := Y) M ⟶ (smallEtalePushforward g).obj (LocConstU.LC M) :=
  ObjectProperty.homMk
    { app V := AddCommGrpCat.ofHom
        (LocallyConstant.comapAddMonoidHom (pullback.fst V.unop.hom g).base.hom)
      naturality V W f := by
        ext s
        apply LocallyConstant.ext
        intro x
        have := congrArg (fun φ : pullback W.unop.hom g ⟶ V.unop.left ↦ φ.base x)
          (bc_map_fstU g f.unop)
        let s' : LocallyConstant V.unop.left M := s
        exact congrArg s' this.symm }

lemma phiLC_toSheafify {Xs : Scheme.{u}} (V : Xs.Etale) (k : M) :
    (LocConstU.phiLC (X := Xs) M).hom.app (op V)
      ((toSheafify (smallEtaleSiteTopology Xs) ((Functor.const _).obj M)).app (op V) k) =
        LocallyConstant.const _ k :=
  ConcreteCategory.congr_hom
    (congrArg (fun φ ↦ φ.app (op V)) (LocConstU.toSheafify_phiLC (X := Xs) M)) k

theorem phiLC_lcRestr :
    LocConstU.phiLC M ≫ lcRestr g M =
      betaConst g M ≫ (smallEtalePushforward g).map (LocConstU.phiLC M) := by
  apply ((constAdjU Y).homEquiv M _).injective
  ext k
  rw [constAdjU_homEquiv_apply, constAdjU_homEquiv_apply]
  let e := PreservesTerminal.iso (smallEtaleBaseChange g)
  let y := (toSheafify (smallEtaleSiteTopology Y') ((Functor.const _).obj M)).app
    (op (⊤_ SmallEtaleSite Y')) k
  have hβ : (const Y' M).obj.map e.inv.op ((betaConst g M).hom.app (op (⊤_ _))
      ((toSheafify (smallEtaleSiteTopology Y) ((Functor.const _).obj M)).app (op (⊤_ _)) k)) =
      y := by
    have := ConcreteCategory.congr_hom (betaConst_unitU g M) k
    rw [ConcreteCategory.comp_apply, constAdjU_homEquiv_apply, ← Adjunction.homEquiv_id,
      constAdjU_homEquiv_apply] at this
    exact this
  have hβ' : (betaConst g M).hom.app (op (⊤_ _))
      ((toSheafify (smallEtaleSiteTopology Y) ((Functor.const _).obj M)).app (op (⊤_ _)) k) =
      (const Y' M).obj.map e.hom.op y := by
    rw [← hβ, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Iso.hom_inv_id,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  change (lcRestr g M).hom.app (op (⊤_ _)) ((LocConstU.phiLC M).hom.app (op (⊤_ _)) _) =
    (LocConstU.phiLC M).hom.app (op ((smallEtaleBaseChange g).obj (⊤_ _)))
      ((betaConst g M).hom.app (op (⊤_ _)) _)
  rw [phiLC_toSheafify, hβ']
  have hnat := ConcreteCategory.congr_hom ((LocConstU.phiLC (X := Y') M).hom.naturality e.hom.op) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  rw [hnat, phiLC_toSheafify]
  rfl

/-- The adjoint `g^* LC_M → LC_M` of the restriction of locally constant functions. -/
def lcRestrFlat : (smallEtalePullback g).obj (LocConstU.LC M) ⟶ LocConstU.LC M :=
  ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).symm (lcRestr g M)

lemma lcRestr_eq :
    lcRestr g M = (smallEtalePullbackPushforwardAdjunction g).unit.app _ ≫
      (smallEtalePushforward g).map (lcRestrFlat g M) := by
  calc lcRestr g M = (smallEtalePullbackPushforwardAdjunction g).homEquiv _ _ (lcRestrFlat g M) := by
        rw [lcRestrFlat, Equiv.apply_symm_apply]
    _ = _ := (smallEtalePullbackPushforwardAdjunction g).homEquiv_unit _ _ _

theorem pullback_phiLC_lcRestrFlat :
    (smallEtalePullback g).map (LocConstU.phiLC M) ≫ lcRestrFlat g M =
      (constIso g M).hom ≫ LocConstU.phiLC M := by
  apply ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, lcRestrFlat, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, phiLC_lcRestr]

/-- Pullback of the sheaf of locally constant functions is that sheaf. Registered as an instance. -/
instance isIso_lcRestrFlat : IsIso (lcRestrFlat g M) := by
  have h := pullback_phiLC_lcRestrFlat g M
  have : IsIso ((smallEtalePullback g).map (LocConstU.phiLC M) ≫ lcRestrFlat g M) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left ((smallEtalePullback g).map (LocConstU.phiLC M)) _

end Restr

section Push

lemma bijective_app_of_isIso {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    [IsIso φ] (U : X.Etaleᵒᵖ) : Function.Bijective (φ.hom.app U) := by
  have : IsIso φ.hom := (inferInstance : IsIso ((sheafToPresheaf _ _).map φ))
  exact ConcreteCategory.bijective_of_isIso (φ.hom.app U)

variable {A : Type u} [CommRing A] (I : Ideal A) (M : Ab.{u + 1})

/-- The unit map on global sections for the closed immersion `Spec (A/I) → Spec A`. -/
abbrev unitTop (F : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))) :=
  ((smallEtalePullbackPushforwardAdjunction (specMk I)).unit.app F).hom.app (op (topEtale _))

end Push

end WeilConjectures.Etale.HenselPair


