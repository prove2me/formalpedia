-- Prove2me | Definitions.hex_eb.hex_26.Def_WeilConjectures_HigherDirectImage_SpStalk
-- name    : WeilConjectures_HigherDirectImage_SpStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:00:42.354179+00:00
-- url     : https://prove2.me/theorems/eb26c51a-bc17-5411-97f6-e8b114b6d1b7
-- title:
--   The specialization map on stalks of higher direct images
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. For $f:Y\to S$ qcqs and $Y_{\bar s}^{sh}=Y\times_S\operatorname{Spec}O^{sh}_{\bar s}$, `PhiSp α f q G`: $H^q(Y^{sh}_{\bar s},G)\to H^q(Y^{sh}_{\bar t},G)$ is the pullback along the induced map $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$. The file introduces `nbhdMap α` (neighbourhoods of $\bar s$ to neighbourhoods of $\bar t$), `rhoα`: $O^{sh}_{\bar s}\to O^{sh}_{\bar t}$, `cα`: $\operatorname{Spec}O^{sh}_{\bar t}\to\operatorname{Spec}O^{sh}_{\bar s}$, `nbhdOf`, `phiSp`: $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$, `tSp`, `thetaSp` and `PhiSp`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_66.hex_ae.Def_WeilConjectures_Etale_StalkBaseChangeThm
import Definitions.hex_35.hex_f2.Def_WeilConjectures_HigherDirectImage_SpOSh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The specialization map on stalks of higher direct images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.Etale.CohPb

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

/-- Étale neighbourhoods of `s` as neighbourhoods of `t` through `α`. -/
@[simps]
def nbhdMap : Nbhd s ⥤ Nbhd t where
  obj V := ⟨V.1, α.hom.app V.1 V.2⟩
  map {V W} a := ⟨a.1, by
    have h := NatTrans.naturality_apply α.hom a.1 V.2
    rw [a.2] at h
    exact h.symm⟩

/-- The map `O^sh_s → O^sh_t` induced by a specialization. -/
def rhoα : OSh s ⟶ OSh t :=
  colimit.desc (shDiagram s)
    { pt := OSh t
      ι :=
        { app := fun V ↦ colimit.ι (shDiagram t) (op ((nbhdMap α).obj V.unop))
          naturality := fun V W a ↦ by
            refine (colimit.w (shDiagram t) ((nbhdMap α).map a.unop).op).trans ?_
            exact (Category.comp_id _).symm } }

@[reassoc]
lemma ι_rhoα (V : Nbhd s) :
    colimit.ι (shDiagram s) (op V) ≫ rhoα α = colimit.ι (shDiagram t) (op ((nbhdMap α).obj V)) :=
  colimit.ι_desc _ _

/-- The morphism `Spec O^sh_t → Spec O^sh_s`. -/
def cα : Spec (OSh t) ⟶ Spec (OSh s) := Spec.map (rhoα α)

section Affine

local instance spStalkIsAffine (j : I₀ s) : IsAffine ((J₀ s).obj j).1.left := ((incl s).obj j).2

/-- The neighbourhood of `s` attached to an étale scheme with a point. -/
abbrev nbhdOf (j : I₀ s) : Nbhd t := ⟨(D₀ s).obj j, α.hom.app _ ((J₀ s).obj j).2⟩

local instance spStalkIsAffine2 (j : I₀ s) : IsAffine (nbhdOf α j).1.left := ((incl s).obj j).2

lemma cα_sig_of (j : I₀ s) :
    cα α ≫ sig s ((J₀ s).obj j) = sig t (nbhdOf α j) := by
  rw [cα, sig, sig, ← Category.assoc, ← Spec.map_comp, ι_rhoα]
  rfl

lemma cα_tc : cα α ≫ tc s = tc t := by
  rw [← sig_tc s ((J₀ s).obj (i₀ s)), ← Category.assoc, cα_sig_of]
  exact sig_tc t (nbhdOf α (i₀ s))

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

lemma phiSp_cond : psh t f ≫ f = (pullback.snd f (tc t) ≫ cα α) ≫ tc s := by
  rw [Category.assoc, cα_tc, pullback.condition]

/-- The map `Y ×_S Spec O^sh_t → Y ×_S Spec O^sh_s`. -/
def phiSp : Ysh t f ⟶ Ysh s f := pullback.lift _ _ (phiSp_cond α f)

lemma phiSp_psh : phiSp α f ≫ psh s f = psh t f := pullback.lift_fst _ _ _

@[reassoc]
lemma phiSp_snd : phiSp α f ≫ pullback.snd f (tc s) = pullback.snd f (tc t) ≫ cα α :=
  pullback.lift_snd _ _ _

/-- The terminal-object comparison along `phiSp`. -/
def tSp : topEt (Ysh t f) ⟶ (smallEtaleBaseChange (phiSp α f)).obj (topEt (Ysh s f)) :=
  MorphismProperty.Over.homMk (pullback.lift (phiSp α f) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _) trivial

@[reassoc]
lemma tSp_left_fst :
    (tSp α f).left ≫ pullback.fst (topEt (Ysh s f)).hom (phiSp α f) = phiSp α f :=
  pullback.lift_fst _ _ _

/-- The comparison of pulled-back sheaves along `phiSp`. -/
def thetaSp (G : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback (phiSp α f)).obj ((smallEtalePullback (psh s f)).obj G) ⟶
      (pstar (psh t f)).obj G :=
  (smallEtalePullbackComp _ _).inv.app G ≫ eqToHom (by rw [phiSp_psh]) ≫
    (pstarIso (psh t f)).inv.app G

lemma PhiSp_map_zero (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    (Ext.mk₀ ((freeSheafFunctor _).map (tSp α f))).comp
      ((pbExt (phiSp α f) q _ _ ((0 : Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh s f)) (topEt _)) ((pstar (psh s f)).obj G) q).comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaSp α f G)) (add_zero q)) (zero_add q) = 0 := by
  rw [Ext.zero_comp, map_zero, Ext.zero_comp, Ext.comp_zero]

set_option maxHeartbeats 300000 in
lemma PhiSp_map_add (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (a b : Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh s f)) (topEt _))
        ((pstar (psh s f)).obj G) q) :
    (Ext.mk₀ ((freeSheafFunctor _).map (tSp α f))).comp
      ((pbExt (phiSp α f) q _ _ ((a + b).comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaSp α f G)) (add_zero q)) (zero_add q) =
    (Ext.mk₀ ((freeSheafFunctor _).map (tSp α f))).comp
      ((pbExt (phiSp α f) q _ _ (a.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaSp α f G)) (add_zero q)) (zero_add q) +
    (Ext.mk₀ ((freeSheafFunctor _).map (tSp α f))).comp
      ((pbExt (phiSp α f) q _ _ (b.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaSp α f G)) (add_zero q)) (zero_add q) := by
  rw [Ext.add_comp, map_add, Ext.add_comp, Ext.comp_add]

set_option maxHeartbeats 300000 in

/-- Pullback `H^q(Y^sh_s, G) → H^q(Y^sh_t, G)` along `phiSp`. -/
def PhiSp (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh s f)) (topEt _)) ((pstar (psh s f)).obj G) q →+
      Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh t f)) (topEt _)) ((pstar (psh t f)).obj G) q
    where
  toFun w := (Ext.mk₀ ((freeSheafFunctor _).map (tSp α f))).comp
    ((pbExt (phiSp α f) q _ _ (w.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
      (Ext.mk₀ (thetaSp α f G)) (add_zero q)) (zero_add q)
  map_zero' := PhiSp_map_zero α f q G
  map_add' a b := PhiSp_map_add α f q G a b

lemma PhiSp_apply (q : ℕ) (G : SmallEtaleAbelianSheaf Y) w :
    PhiSp α f q G w = (Ext.mk₀ ((freeSheafFunctor _).map (tSp α f))).comp
      ((pbExt (phiSp α f) q _ _ (w.comp (Ext.mk₀ ((pstarIso _).hom.app G)) (add_zero q))).comp
        (Ext.mk₀ (thetaSp α f G)) (add_zero q)) (zero_add q) := rfl

end Affine

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

end WeilConjectures.HigherDirectImage.Sp


