-- Prove2me | Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
-- name    : WeilConjectures_Etale_HigherDirectImageBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:08:25.67616+00:00
-- url     : https://prove2.me/theorems/a27d6cc4-b6d3-5e81-91b4-1887bfddb098
-- title:
--   The base change morphism for higher direct images of étale sheaves
-- statement:
--   For a cartesian square $Y'=Y\times_XX'$ of schemes (universe $u$) with $f:Y\to X$, $g:X'\to X$:
--   - `pullbackFreeIso g' W`: $g'^{*}\mathbb Z[W]\cong\mathbb Z[W\times_YY']$; `bcFree` the comparison map of free sheaves through the canonical base change of étale objects.
--   - `relHBaseChange`, `relHBaseChangePre`: pullback of classes $\operatorname{Ext}^q(\mathbb Z[V\times_XY],G)\to\operatorname{Ext}^q(\mathbb Z[(V\times_XX')\times_{X'}Y'],g'^{*}G)$, natural in $V$ and $G$.
--   - `higherDirectImageToPush`: the induced map $R^qf_*G\to g_*R^qf'_*g'^{*}G$ after sheafification; `higherDirectImageBaseChange` its adjoint $g^{*}R^qf_*G\to R^qf'_*g'^{*}G$, natural in $G$ (`higherDirectImageBaseChangeNat`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base change morphism for higher direct images of étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

/-- The isomorphism `g'^* ℤ[W] ≅ ℤ[W ×_Y Y']`. -/
abbrev pullbackFreeIso {Y Y' : Scheme.{u}} (g' : Y' ⟶ Y) (W : SmallEtaleSite Y) :
    (smallEtalePullback g').obj (freeSheaf (smallEtaleSiteTopology Y) W) ≅
      freeSheaf (smallEtaleSiteTopology Y') ((smallEtaleBaseChange g').obj W) :=
  leftAdjFreeIso (smallEtaleSiteTopology Y') (smallEtaleSiteTopology Y) (smallEtaleBaseChange g')
    (smallEtalePullbackPushforwardAdjunction g') W

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

/-- The comparison map between free sheaves of the two base changes of an étale `X`-scheme. -/
def bcFree (V : SmallEtaleSite X) :
    freeSheaf (smallEtaleSiteTopology Y') ((smallEtaleBaseChange f').obj
        ((smallEtaleBaseChange g).obj V)) ⟶
      (smallEtalePullback g').obj (freeSheaf (smallEtaleSiteTopology Y)
        ((smallEtaleBaseChange f).obj V)) :=
  (freeSheafFunctor _).map ((bcTau h).app V) ≫ (pullbackFreeIso g' _).inv

lemma bcFree_naturality {V V' : SmallEtaleSite X} (a : V' ⟶ V) :
    (freeSheafFunctor _).map ((smallEtaleBaseChange f').map ((smallEtaleBaseChange g).map a)) ≫
        bcFree h V =
      bcFree h V' ≫ (smallEtalePullback g').map
        ((freeSheafFunctor _).map ((smallEtaleBaseChange f).map a)) := by
  rw [bcFree, bcFree, Category.assoc, leftAdjFreeIso_inv_naturality, ← Category.assoc,
    ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact (bcTau h).naturality a

/-- Pullback along `g'` of `Ext^q(ℤ[V ×_X Y], G)`. -/
def relHBaseChange (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : SmallEtaleSite X) :
    Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q →+
      Ext (freeSheaf (smallEtaleSiteTopology Y') ((smallEtaleBaseChange f').obj
        ((smallEtaleBaseChange g).obj V))) ((smallEtalePullback g').obj G) q where
  toFun x := (Ext.mk₀ (bcFree h V)).comp (x.mapExactFunctor (smallEtalePullback g')) (zero_add q)
  map_zero' := by simp [Ext.mapExactFunctor_zero]
  map_add' a b := by simp [Ext.mapExactFunctor_add, Ext.comp_add]

lemma relHBaseChange_apply (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : SmallEtaleSite X)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q) :
    relHBaseChange h q G V x =
      (Ext.mk₀ (bcFree h V)).comp (x.mapExactFunctor (smallEtalePullback g')) (zero_add q) := rfl

lemma relHBaseChange_naturality (q : ℕ) (G : SmallEtaleAbelianSheaf Y) {V V' : SmallEtaleSite X}
    (a : V' ⟶ V)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q) :
    relHBaseChange h q G V'
        ((Ext.mk₀ ((freeSheafFunctor _).map ((smallEtaleBaseChange f).map a))).comp x
          (zero_add q)) =
      (Ext.mk₀ ((freeSheafFunctor _).map ((smallEtaleBaseChange f').map
        ((smallEtaleBaseChange g).map a)))).comp (relHBaseChange h q G V x) (zero_add q) := by
  rw [relHBaseChange_apply, relHBaseChange_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, bcFree_naturality]

/-- The pullback maps of relative cohomology presheaves, as a natural transformation. -/
def relHBaseChangePre (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    relHPre f q G ⟶ (smallEtaleBaseChange g).op ⋙ relHPre f' q ((smallEtalePullback g').obj G) where
  app V := AddCommGrpCat.ofHom (relHBaseChange h q G V.unop)
  naturality {V V'} a := by
    ext x
    exact relHBaseChange_naturality h q G a.unop x

/-- The map `R^q f_* G ⟶ g_* R^q f'_* g'^* G`. -/
def higherDirectImageToPush (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    (higherDirectImage f q).obj G ⟶
      (smallEtalePushforward g).obj ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)) :=
  ((sheafificationAdjunction _ _).homEquiv _ _).symm
    (relHBaseChangePre h q G ≫ Functor.whiskerLeft (smallEtaleBaseChange g).op
      (toSheafify (smallEtaleSiteTopology X') (relHPre f' q ((smallEtalePullback g').obj G))))

/-- The base change morphism `g^* R^q f_* G ⟶ R^q f'_* g'^* G`. -/
def higherDirectImageBaseChange (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback g).obj ((higherDirectImage f q).obj G) ⟶
      (higherDirectImage f' q).obj ((smallEtalePullback g').obj G) :=
  ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).symm (higherDirectImageToPush h q G)

lemma relHBaseChange_naturality_right (q : ℕ) {G G' : SmallEtaleAbelianSheaf Y} (φ : G ⟶ G')
    (V : SmallEtaleSite X)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q) :
    relHBaseChange h q G' V (x.comp (Ext.mk₀ φ) (add_zero q)) =
      (relHBaseChange h q G V x).comp (Ext.mk₀ ((smallEtalePullback g').map φ)) (add_zero q) := by
  rw [relHBaseChange_apply, relHBaseChange_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

lemma relHBaseChangePre_naturality (q : ℕ) {G G' : SmallEtaleAbelianSheaf Y} (φ : G ⟶ G') :
    (relHFunctor f q).map φ ≫
        relHBaseChangePre h q G' =
      relHBaseChangePre h q G ≫ Functor.whiskerLeft (smallEtaleBaseChange g).op
        ((relHFunctor f' q).map
          ((smallEtalePullback g').map φ)) := by
  ext V x
  exact relHBaseChange_naturality_right h q φ V.unop x

lemma higherDirectImageToPush_naturality (q : ℕ) {G G' : SmallEtaleAbelianSheaf Y} (φ : G ⟶ G') :
    (higherDirectImage f q).map φ ≫ higherDirectImageToPush h q G' =
      higherDirectImageToPush h q G ≫ (smallEtalePushforward g).map
        ((higherDirectImage f' q).map ((smallEtalePullback g').map φ)) := by
  change (presheafToSheaf _ _).map ((relHFunctor f q).map φ) ≫ _ = _
  rw [higherDirectImageToPush, higherDirectImageToPush,
    ← Adjunction.homEquiv_naturality_left_symm]
  erw [← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [← Category.assoc, relHBaseChangePre_naturality, Category.assoc, Category.assoc]
  congr 1
  exact congrArg (Functor.whiskerLeft (smallEtaleBaseChange g).op)
    (toSheafify_naturality (smallEtaleSiteTopology X')
      ((relHFunctor f' q).map ((smallEtalePullback g').map φ)))

/-- The base change morphism as a natural transformation. -/
def higherDirectImageBaseChangeNat (q : ℕ) :
    higherDirectImage f q ⋙ smallEtalePullback g ⟶
      smallEtalePullback g' ⋙ higherDirectImage f' q where
  app G := higherDirectImageBaseChange h q G
  naturality {G G'} φ := by
    change (smallEtalePullback g).map ((higherDirectImage f q).map φ) ≫
        ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).symm
          (higherDirectImageToPush h q G') =
      ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).symm
          (higherDirectImageToPush h q G) ≫ _
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg _ (higherDirectImageToPush_naturality h q φ)

end WeilConjectures.Etale


