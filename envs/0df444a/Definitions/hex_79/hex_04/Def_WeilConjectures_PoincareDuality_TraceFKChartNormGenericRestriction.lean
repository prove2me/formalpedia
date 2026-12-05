-- Prove2me | Definitions.hex_79.hex_04.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericRestriction
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGenericRestriction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T03:32:29.618971+00:00
-- url     : https://prove2.me/theorems/79043fdf-fb6d-5b3f-9832-36abf055d5e1
-- title:
--   Restriction maps in a square of base changes
-- statement:
--   The comparison of iterated base changes of étale objects, and of pushforwards, in a commutative square.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_c6.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKChartNormEtaleBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps in a square of base changes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
  {u : X' ⟶ X} {v : Y' ⟶ Y} (h : IsPullback u g f v) (V : Y.Etale)

set_option backward.isDefEq.respectTransparency.types false in

/-- The comparison of iterated base changes of an étale object in a commutative square. -/
def chartNormSquareRestriction :
    (smallEtaleBaseChange g).obj ((smallEtaleBaseChange v).obj V) ⟶
      (smallEtaleBaseChange u).obj ((smallEtaleBaseChange f).obj V) :=
  MorphismProperty.Over.homMk
    (pullback.lift (chartNormBaseChangeMap h V)
      (pullback.snd ((smallEtaleBaseChange v).obj V).hom g) (pullback.lift_snd _ _ _))
    (pullback.lift_snd _ _ _) trivial

/-- Base change along a composite, to the iterated base change. -/
private def liftCompHom (V : Y.Etale) (f : X ⟶ Y) (u : X' ⟶ X) :
    (smallEtaleBaseChange (u ≫ f)).obj V ⟶
      (smallEtaleBaseChange u).obj ((smallEtaleBaseChange f).obj V) :=
  MorphismProperty.Over.homMk
    (pullback.lift
      (pullback.lift (pullback.fst V.hom (u ≫ f)) (pullback.snd V.hom (u ≫ f) ≫ u)
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.snd V.hom (u ≫ f)) (pullback.lift_snd _ _ _))
    (pullback.lift_snd _ _ _) trivial

/-- The iterated base change, to the base change along the composite. -/
private def liftCompInv (V : Y.Etale) (v : Y' ⟶ Y) (g : X' ⟶ Y') :
    (smallEtaleBaseChange g).obj ((smallEtaleBaseChange v).obj V) ⟶
      (smallEtaleBaseChange (g ≫ v)).obj V :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst (pullback.snd V.hom v) g ≫ pullback.fst V.hom v)
      (pullback.snd (pullback.snd V.hom v) g)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc]))
    (pullback.lift_snd _ _ _) trivial

/-- Base change along equal morphisms. -/
private def liftCongr (V : Y.Etale) {a b : X' ⟶ Y} (e : a = b) :
    (smallEtaleBaseChange b).obj V ⟶ (smallEtaleBaseChange a).obj V :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst V.hom b) (pullback.snd V.hom b)
      (by rw [pullback.condition, e]))
    (pullback.lift_snd _ _ _) trivial

private theorem liftCompHom_first :
    (liftCompHom V f u).left ≫ pullback.fst (pullback.snd V.hom f) u ≫
        pullback.fst V.hom f = pullback.fst V.hom (u ≫ f) := by
  change pullback.lift _ (pullback.snd V.hom (u ≫ f)) _ ≫
    pullback.fst (pullback.snd V.hom f) u ≫ pullback.fst V.hom f = _
  simp only [pullback.lift_fst_assoc, pullback.lift_fst]

private theorem liftCompHom_middle :
    (liftCompHom V f u).left ≫ pullback.fst (pullback.snd V.hom f) u ≫
        pullback.snd V.hom f = pullback.snd V.hom (u ≫ f) ≫ u := by
  change pullback.lift _ (pullback.snd V.hom (u ≫ f)) _ ≫
    pullback.fst (pullback.snd V.hom f) u ≫ pullback.snd V.hom f = _
  simp only [pullback.lift_fst_assoc, pullback.lift_snd]

private theorem liftCompHom_last :
    (liftCompHom V f u).left ≫ pullback.snd (pullback.snd V.hom f) u =
        pullback.snd V.hom (u ≫ f) :=
  pullback.lift_snd _ _ _

private theorem liftCompInv_first :
    (liftCompInv V v g).left ≫ pullback.fst V.hom (g ≫ v) =
        pullback.fst (pullback.snd V.hom v) g ≫ pullback.fst V.hom v :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem liftCompInv_last :
    (liftCompInv V v g).left ≫ pullback.snd V.hom (g ≫ v) =
        pullback.snd (pullback.snd V.hom v) g :=
  pullback.lift_snd _ _ _

private theorem liftCongr_first {a b : X' ⟶ Y} (e : a = b) :
    (liftCongr V e).left ≫ pullback.fst V.hom a = pullback.fst V.hom b :=
  pullback.lift_fst _ _ _

@[reassoc] private theorem liftCongr_last {a b : X' ⟶ Y} (e : a = b) :
    (liftCongr V e).left ≫ pullback.snd V.hom a = pullback.snd V.hom b :=
  pullback.lift_snd _ _ _

private theorem chartNormSquareRestriction_comp :
    liftCompInv V v g ≫ liftCongr V h.w ≫ liftCompHom V f u =
      chartNormSquareRestriction h V := by
  apply MorphismProperty.Over.Hom.ext
  let q := chartNormBaseChangeMap h V
  let a := pullback.fst (pullback.snd V.hom v) g
  let b := pullback.snd (pullback.snd V.hom v) g
  change (liftCompInv V v g).left ≫ (liftCongr V h.w).left ≫ (liftCompHom V f u).left =
    pullback.lift q b (pullback.lift_snd _ _ _)
  let L := (liftCompInv V v g).left
  let C := (liftCongr V h.w).left
  let H := (liftCompHom V f u).left
  let w := pullback.snd V.hom f
  let e := pullback.lift q b (pullback.lift_snd _ _ _)
  apply pullback.hom_ext (f := w) (g := u)
  · change (L ≫ C ≫ H) ≫ pullback.fst w u = e ≫ pullback.fst w u
    have he : e ≫ pullback.fst w u = q := pullback.lift_fst _ _ _
    rw [he]
    apply pullback.hom_ext (f := V.hom) (g := f)
    · have hq : q ≫ pullback.fst V.hom f = a ≫ pullback.fst V.hom v :=
        pullback.lift_fst _ _ _
      change (L ≫ C ≫ H ≫ pullback.fst w u) ≫ pullback.fst V.hom f =
        q ≫ pullback.fst V.hom f
      dsimp only [L, C, H, w]
      simp only [Category.assoc, liftCompHom_first, liftCongr_first, liftCompInv_first, hq]
      rfl
    · have hq : q ≫ w = b ≫ u := pullback.lift_snd _ _ _
      change (L ≫ C ≫ H ≫ pullback.fst w u) ≫ w = q ≫ w
      dsimp only [L, C, H, w] at hq ⊢
      simp only [Category.assoc, liftCompHom_middle, liftCongr_last_assoc,
        liftCompInv_last_assoc, hq]
      rfl
  · change (L ≫ C ≫ H) ≫ pullback.snd w u = e ≫ pullback.snd w u
    have he : e ≫ pullback.snd w u = b := pullback.lift_snd _ _ _
    rw [he]
    dsimp only [L, C, H, w, b]
    simp only [Category.assoc, liftCompHom_last, liftCongr_last, liftCompInv_last]

/-- The comparison of base changes of `V` in the square. -/
private def chartNormSquareSiteMap (w : u ≫ f = g ≫ v) (V : Y.Etale) :
    (smallEtaleBaseChange g).obj ((smallEtaleBaseChange v).obj V) ⟶
      (smallEtaleBaseChange u).obj ((smallEtaleBaseChange f).obj V) :=
  liftCompInv V v g ≫ liftCongr V w ≫ liftCompHom V f u

private theorem chartNormSquareCanonical_app (w : u ≫ f = g ≫ v)
    (F : SmallEtaleAbelianSheaf X') (V : Y.Etale) :
    let e := eqToHom (congrArg smallEtalePushforward w)
    ((smallEtalePushforwardComp u f).hom.app F ≫ e.app F ≫
      (smallEtalePushforwardComp g v).inv.app F).hom.app (op V) =
        F.obj.map (chartNormSquareSiteMap w V).op := by
  dsimp only
  have h₁ : ((smallEtalePushforwardComp u f).hom.app F).hom.app (op V) =
      F.obj.map (liftCompHom V f u).op := smallEtalePushforwardComp_hom_app_app u f F V
  have h₂ : ((eqToHom (congrArg smallEtalePushforward w)).app F).hom.app (op V) =
      F.obj.map (liftCongr V w).op := smallEtalePushforward_eqToHom_app_app w F V
  have h₃ : ((smallEtalePushforwardComp g v).inv.app F).hom.app (op V) =
      F.obj.map (liftCompInv V v g).op := smallEtalePushforwardComp_inv_app_app g v F V
  rw [sheafHom_comp_app, sheafHom_comp_app, h₁, h₂, h₃]
  simp only [chartNormSquareSiteMap, op_comp, Functor.map_comp, Category.assoc]

private theorem chartNormSquareSiteMap_naturality (w : u ≫ f = g ≫ v)
    (F : SmallEtaleAbelianSheaf X') {V W : SmallEtaleSite Y} (a : op V ⟶ op W) :
    ((smallEtalePushforward f).obj ((smallEtalePushforward u).obj F)).obj.map a ≫
        F.obj.map (chartNormSquareSiteMap w W).op =
      F.obj.map (chartNormSquareSiteMap w V).op ≫
        ((smallEtalePushforward v).obj ((smallEtalePushforward g).obj F)).obj.map a := by
  have hV : ((smallEtalePushforwardComp u f).hom.app F ≫
      (eqToHom (congrArg smallEtalePushforward w)).app F ≫
        (smallEtalePushforwardComp g v).inv.app F).hom.app (op V) =
          F.obj.map (chartNormSquareSiteMap w V).op :=
    chartNormSquareCanonical_app w F V
  have hW : ((smallEtalePushforwardComp u f).hom.app F ≫
      (eqToHom (congrArg smallEtalePushforward w)).app F ≫
        (smallEtalePushforwardComp g v).inv.app F).hom.app (op W) =
          F.obj.map (chartNormSquareSiteMap w W).op :=
    chartNormSquareCanonical_app w F W
  rw [← hV, ← hW]
  exact ((smallEtalePushforwardComp u f).hom.app F ≫
    (eqToHom (congrArg smallEtalePushforward w)).app F ≫
      (smallEtalePushforwardComp g v).inv.app F).hom.naturality a

/-- The comparison `f_* u_* ⟶ v_* g_*` of pushforwards in the square. -/
def chartNormSquareComparison (w : u ≫ f = g ≫ v) (F : SmallEtaleAbelianSheaf X') :
    (smallEtalePushforward f).obj ((smallEtalePushforward u).obj F) ⟶
      (smallEtalePushforward v).obj ((smallEtalePushforward g).obj F) where
  hom :=
    { app := fun V ↦ F.obj.map (chartNormSquareSiteMap w V.unop).op
      naturality := by
        rintro ⟨V⟩ ⟨W⟩ a
        exact chartNormSquareSiteMap_naturality w F a }

theorem chartNormSquareComparison_named_app (F : SmallEtaleAbelianSheaf X')
    (w : u ≫ f = g ≫ v) :
    (chartNormSquareComparison w F).hom.app (op V) =
        F.obj.map (chartNormSquareRestriction h V).op := by
  change F.obj.map (chartNormSquareSiteMap w V).op = _
  have hw : w = h.w := Subsingleton.elim _ _
  have hm : chartNormSquareSiteMap w V = chartNormSquareRestriction h V :=
    (congrArg (fun t ↦ chartNormSquareSiteMap t V) hw).trans
      (chartNormSquareRestriction_comp h V)
  exact congrArg (fun a ↦ F.obj.map a.op) hm

end WeilConjectures.PoincareDuality.TraceFK


