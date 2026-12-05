-- Prove2me | Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange
-- name    : WeilConjectures_Etale_StalkBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:00:24.989394+00:00
-- url     : https://prove2.me/theorems/3d45c928-037f-5830-828e-8a5b12c15898
-- title:
--   The base change map on cohomology of strict henselization fibres
-- statement:
--   Let $Y'=Y\times_XX'$ be a cartesian square with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$, $g':Y'\to Y$, $f$ and $f'$ quasi-compact and quasi-separated, and $s'$ a geometric point of $X'$ with separably closed field.
--   - `phiY h s'`: the map $Y'\times_{X'}\operatorname{Spec}\mathcal O^{sh}_{s'}\to Y\times_X\operatorname{Spec}\mathcal O^{sh}_{gs'}$; `tY` its action on final étale objects.
--   - `thetaBC`, `PhiBC h s' q G`: the induced map $H^q(Y\times_X\operatorname{Spec}\mathcal O^{sh}_{gs'},G|)\to H^q(Y'\times_{X'}\operatorname{Spec}\mathcal O^{sh}_{s'},(g'^{*}G)|)$.
--   - Compatibilities of the relative cohomology base change maps with base change of étale objects.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base change map on cohomology of strict henselization fibres -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim CohPb

@[reassoc]
lemma bcComp_inv_left_fst {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (W : C.Etale) :
    ((bcComp a b).inv.app W).left ≫ pullback.fst W.hom (a ≫ b) =
      pullback.fst ((smallEtaleBaseChange b).obj W).hom a ≫ pullback.fst W.hom b := by
  have h := MorphismProperty.Over.pullbackComp_left_fst_fst (P := @AlgebraicGeometry.Etale)
    (Q := ⊤) a b W
  rw [← h, ← Category.assoc, ← MorphismProperty.Comma.comp_left]
  erw [Iso.inv_hom_id_app]
  exact (Category.id_comp _).symm

@[reassoc]
lemma eqToHom_bc_left_fst {A B : Scheme.{u}} {c c' : A ⟶ B} (e : c = c') (W : B.Etale)
    (h : (smallEtaleBaseChange c).obj W = (smallEtaleBaseChange c').obj W) :
    (eqToHom h).left ≫ pullback.fst W.hom c' = pullback.fst W.hom c := by
  subst e
  rw [eqToHom_refl]
  exact Category.id_comp _

@[reassoc]
lemma cY_π_fst {S Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (j : I₀ s) :
    (cY s f).π.app j ≫ pullback.fst ((D₀ s).obj j).hom f =
      pullback.snd f (tc s) ≫ (cD s).π.app j := by
  rw [bcCone_π_app, Category.assoc, pullbackSymmetry_hom_comp_fst]
  exact pbConeπ_snd _ _ _ _ _ j

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

lemma relHBaseChange_eq (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : X.Etale) x :
    relHBaseChange h q G V x = (Ext.mk₀ ((freeSheafFunctor _).map ((bcTau h).app V))).comp
      (pbExt g' q G _ x) (zero_add q) := by
  rw [relHBaseChange_apply, pbExt_apply, bcFree, Ext.mk₀_comp_mk₀_assoc]

include h in
lemma phiY_cond :
    (psh s' f' ≫ g') ≫ f = (pullback.snd f' (tc s') ≫ psi g s') ≫ tc (s' ≫ g) := by
  rw [Category.assoc, h.w, ← Category.assoc, pullback.condition, Category.assoc,
    Category.assoc, psi_tc]

/-- The map between the base changes to strict henselizations induced by the square. -/
def phiY : Ysh s' f' ⟶ Ysh (s' ≫ g) f :=
  pullback.lift _ _ (phiY_cond h s')

lemma phiY_psh : phiY h s' ≫ psh (s' ≫ g) f = psh s' f' ≫ g' := pullback.lift_fst _ _ _

@[reassoc]
lemma phiY_snd : phiY h s' ≫ pullback.snd f (tc (s' ≫ g)) = pullback.snd f' (tc s') ≫ psi g s' :=
  pullback.lift_snd _ _ _

/-- The action of `phiY` on final étale objects. -/
def tY : topEt (Ysh s' f') ⟶ (smallEtaleBaseChange (phiY h s')).obj (topEt (Ysh (s' ≫ g) f)) :=
  MorphismProperty.Over.homMk (pullback.lift (phiY h s') (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _) trivial

@[reassoc]
lemma tY_left_fst : (tY h s').left ≫ pullback.fst (𝟙 _) (phiY h s') = phiY h s' :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma bc_map_fst' {A B : Scheme.{u}} (a : A ⟶ B) {V V' : B.Etale} (t : V' ⟶ V) :
    ((smallEtaleBaseChange a).map t).left ≫ pullback.fst V.hom a =
      pullback.fst V'.hom a ≫ t.left := ProLim.bc_map_fst a t

@[reassoc]
lemma comp_bc_inv_left_fst {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (W : C.Etale)
    {Z : A.Etale} {V' : B.Etale} (x : Z ⟶ (smallEtaleBaseChange a).obj V')
    (t : V' ⟶ (smallEtaleBaseChange b).obj W) :
    (x ≫ (smallEtaleBaseChange a).map t ≫ (bcComp a b).inv.app W).left ≫
        pullback.fst W.hom (a ≫ b) =
      x.left ≫ pullback.fst V'.hom a ≫ t.left ≫ pullback.fst W.hom b := by
  rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, Category.assoc,
    Category.assoc, bcComp_inv_left_fst, bc_map_fst'_assoc]

@[reassoc]
lemma bcTau_left_fst_fst (V : X.Etale) :
    ((bcTau h).app V).left ≫ pullback.fst ((smallEtaleBaseChange f).obj V).hom g' ≫
        pullback.fst V.hom f =
      pullback.fst ((smallEtaleBaseChange g).obj V).hom f' ≫ pullback.fst V.hom g :=
  bcTauLeft_fst_fst h V.hom

@[reassoc]
lemma bcTau_comp_left_fst_fst (V : X.Etale) {W : Y'.Etale}
    (t : W ⟶ (smallEtaleBaseChange f').obj ((smallEtaleBaseChange g).obj V)) :
    (t ≫ (bcTau h).app V).left ≫ pullback.fst ((smallEtaleBaseChange f).obj V).hom g' ≫
        pullback.fst V.hom f =
      t.left ≫ pullback.fst ((smallEtaleBaseChange g).obj V).hom f' ≫ pullback.fst V.hom g := by
  rw [MorphismProperty.Comma.comp_left, Category.assoc, bcTau_left_fst_fst]

@[reassoc]
lemma gamma_left_fst' {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
    {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    (j : I) : (gamma p hp j).left ≫ pullback.fst (E.obj j).hom p = c.π.app j :=
  gamma_left_fst p hp j

/-- Comparison of the two pullbacks of `G` to the base change over `s'`. -/
def thetaBC (G : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback (phiY h s')).obj ((smallEtalePullback (psh (s' ≫ g) f)).obj G) ⟶
      (pstar (psh s' f')).obj ((smallEtalePullback g').obj G) :=
  (smallEtalePullbackComp _ _).inv.app G ≫
    eqToHom (by rw [phiY_psh]) ≫ (smallEtalePullbackComp _ _).hom.app G ≫
      (pstarIso (psh s' f')).inv.app _

lemma PhiBC_map_zero (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    (Ext.mk₀ ((freeSheafFunctor _).map (tY h s'))).comp
      ((pbExt (phiY h s') q _ _ ((0 : Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh (s' ≫ g) f)) (topEt _))
        ((pstar (psh (s' ≫ g) f)).obj G) q).comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaBC h s' G)) (add_zero q)) (zero_add q) = 0 := by
  rw [Ext.zero_comp, map_zero, Ext.zero_comp, Ext.comp_zero]

set_option maxHeartbeats 300000 in
lemma PhiBC_map_add (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (a b : Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh (s' ≫ g) f)) (topEt _))
        ((pstar (psh (s' ≫ g) f)).obj G) q) :
    (Ext.mk₀ ((freeSheafFunctor _).map (tY h s'))).comp
      ((pbExt (phiY h s') q _ _ ((a + b).comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaBC h s' G)) (add_zero q)) (zero_add q) =
    (Ext.mk₀ ((freeSheafFunctor _).map (tY h s'))).comp
      ((pbExt (phiY h s') q _ _ (a.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaBC h s' G)) (add_zero q)) (zero_add q) +
    (Ext.mk₀ ((freeSheafFunctor _).map (tY h s'))).comp
      ((pbExt (phiY h s') q _ _ (b.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaBC h s' G)) (add_zero q)) (zero_add q) := by
  rw [Ext.add_comp, map_add, Ext.add_comp, Ext.comp_add]

set_option maxHeartbeats 300000 in

/-- The base change map on cohomology of the strict henselization fibres. -/
def PhiBC (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh (s' ≫ g) f)) (topEt _))
        ((pstar (psh (s' ≫ g) f)).obj G) q →+
      Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh s' f')) (topEt _))
        ((pstar (psh s' f')).obj ((smallEtalePullback g').obj G)) q where
  toFun w := (Ext.mk₀ ((freeSheafFunctor _).map (tY h s'))).comp
    ((pbExt (phiY h s') q _ _ (w.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
      (Ext.mk₀ (thetaBC h s' G)) (add_zero q)) (zero_add q)
  map_zero' := PhiBC_map_zero h s' q G
  map_add' a b := PhiBC_map_add h s' q G a b

lemma PhiBC_apply (q : ℕ) (G : SmallEtaleAbelianSheaf Y) w :
    PhiBC h s' q G w = (Ext.mk₀ ((freeSheafFunctor _).map (tY h s'))).comp
      ((pbExt (phiY h s') q _ _ (w.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaBC h s' G)) (add_zero q)) (zero_add q) := rfl

end WeilConjectures.Etale.ShStalk


