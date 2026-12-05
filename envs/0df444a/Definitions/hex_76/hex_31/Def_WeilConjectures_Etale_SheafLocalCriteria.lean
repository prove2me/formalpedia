-- Prove2me | Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
-- name    : WeilConjectures_Etale_SheafLocalCriteria
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:34:17.466588+00:00
-- url     : https://prove2.me/theorems/76314fc7-5418-563b-b905-f0f4d0e7669d
-- title:
--   Local criteria for sections and morphisms of abelian sheaves
-- statement:
--   Let $(C,J)$ be a site with morphism sets in universe $u$ and abelian sheaves valued in abelian groups of universe $u+1$.
--
--   - Two sections of an abelian sheaf over $V$ that agree after restriction along every morphism of a covering sieve of $V$ are equal.
--   - A morphism of abelian sheaves that is injective on sections over every object is a monomorphism.
--   - **Lifting through a kernel.** Let $S\colon F\to G\to H$ be a short complex of abelian sheaves such that, over every object, $F\to G$ is injective and every section of $G$ killed in $H$ comes from $F$. Then every morphism $k\colon W\to G$ with zero composite to $H$ factors through $F$; the factorization is constructed sectionwise, shown additive and natural, and satisfies $F(k')=k$ on sections.
--
--   Exactness is assumed on sections over each object (a presheaf-level condition), which is stronger than exactness of sheaves.
-- source:
--   Elementary sheaf theory; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local criteria for sections and morphisms of abelian sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}

lemma isSheaf_forget_ab (F : Sheaf J AddCommGrpCat.{u + 1}) :
    Presieve.IsSheaf J (F.obj ⋙ forget AddCommGrpCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ F.obj (forget AddCommGrpCat)).mp F.property)

lemma eq_of_locally (F : Sheaf J AddCommGrpCat.{u + 1}) {V : C} (S : Sieve V) (hS : S ∈ J V)
    (x y : ToType (F.obj.obj (op V)))
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ V), S f → F.obj.map f.op x = F.obj.map f.op y) : x = y :=
  ((isSheaf_forget_ab F) S hS).isSeparatedFor.ext fun _ f hf ↦ h f hf

lemma mono_of_injective {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G)
    (hinj : ∀ Y, Function.Injective (ι.hom.app (op Y))) : Mono ι := by
  have : ∀ Y, Mono (ι.hom.app Y) := fun Y ↦
    (AddCommGrpCat.mono_iff_injective _).2 (hinj Y.unop)
  have : Mono ι.hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf J AddCommGrpCat.{u + 1}).mono_of_mono_map this

section Exact

variable (S : ShortComplex (Sheaf J AddCommGrpCat.{u + 1}))
  (hinj : ∀ Y, Function.Injective (S.f.hom.app (op Y)))
  (hex : ∀ Y (g : ToType (S.X₂.obj.obj (op Y))), S.g.hom.app (op Y) g = 0 →
    ∃ f, S.f.hom.app (op Y) f = g)

lemma comp_app_eq_zero {W' : Sheaf J AddCommGrpCat.{u + 1}} (k : W' ⟶ S.X₂) (hk : k ≫ S.g = 0)
    (Y : Cᵒᵖ) (x : ToType (W'.obj.obj Y)) : S.g.hom.app Y (k.hom.app Y x) = 0 := by
  have := congrArg (fun φ : W' ⟶ S.X₃ ↦ φ.hom.app Y x) hk
  simpa using this

/-- For a section of `W'`, a chosen section of the first term of the short complex mapping to its image under `k`. -/
def kerLiftFun {W' : Sheaf J AddCommGrpCat.{u + 1}} (k : W' ⟶ S.X₂) (hk : k ≫ S.g = 0) (Y : Cᵒᵖ)
    (x : ToType (W'.obj.obj Y)) : ToType (S.X₁.obj.obj Y) :=
  (hex Y.unop (k.hom.app Y x) (comp_app_eq_zero S k hk Y x)).choose

lemma kerLiftFun_spec {W' : Sheaf J AddCommGrpCat.{u + 1}} (k : W' ⟶ S.X₂) (hk : k ≫ S.g = 0)
    (Y : Cᵒᵖ) (x : ToType (W'.obj.obj Y)) :
    S.f.hom.app Y (kerLiftFun S hex k hk Y x) = k.hom.app Y x :=
  (hex Y.unop (k.hom.app Y x) (comp_app_eq_zero S k hk Y x)).choose_spec

/-- The lift through the first term of the short complex, over one object, as an additive map. -/
def kerLiftApp {W' : Sheaf J AddCommGrpCat.{u + 1}} (k : W' ⟶ S.X₂) (hk : k ≫ S.g = 0) (Y : Cᵒᵖ) :
    ToType (W'.obj.obj Y) →+ ToType (S.X₁.obj.obj Y) where
  toFun := kerLiftFun S hex k hk Y
  map_zero' := hinj Y.unop (by
    change S.f.hom.app Y _ = S.f.hom.app Y 0
    rw [kerLiftFun_spec, map_zero, map_zero])
  map_add' x y := hinj Y.unop (by
    change S.f.hom.app Y _ = S.f.hom.app Y (_ + _)
    rw [map_add, kerLiftFun_spec, kerLiftFun_spec, kerLiftFun_spec, map_add])

lemma kerLiftApp_spec {W' : Sheaf J AddCommGrpCat.{u + 1}} (k : W' ⟶ S.X₂) (hk : k ≫ S.g = 0)
    (Y : Cᵒᵖ) (x : ToType (W'.obj.obj Y)) :
    S.f.hom.app Y (kerLiftApp S hinj hex k hk Y x) = k.hom.app Y x :=
  kerLiftFun_spec S hex k hk Y x

/-- The factorization through the first term of the short complex of a morphism killed by the second map, as a morphism of sheaves. -/
def kerLift {W' : Sheaf J AddCommGrpCat.{u + 1}} (k : W' ⟶ S.X₂) (hk : k ≫ S.g = 0) :
    W' ⟶ S.X₁ :=
  ⟨{ app := fun Y ↦ AddCommGrpCat.ofHom (kerLiftApp S hinj hex k hk Y)
     naturality := fun Y Z f ↦ by
       ext x
       apply hinj Z.unop
       change S.f.hom.app Z (kerLiftApp S hinj hex k hk Z (W'.obj.map f x)) =
         S.f.hom.app Z (S.X₁.obj.map f (kerLiftApp S hinj hex k hk Y x))
       rw [kerLiftApp_spec, NatTrans.naturality_apply S.f.hom, kerLiftApp_spec,
         NatTrans.naturality_apply k.hom] }⟩

end Exact

end WeilConjectures.Etale


