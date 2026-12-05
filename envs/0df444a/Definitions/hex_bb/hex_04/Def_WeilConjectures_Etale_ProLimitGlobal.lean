-- Prove2me | Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal
-- name    : WeilConjectures_Etale_ProLimitGlobal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:00.669183+00:00
-- url     : https://prove2.me/theorems/bb04f203-6600-533d-a739-9e8425a27056
-- title:
--   Global cohomology of a limit as a colimit: the comparison maps
-- statement:
--   - `topEt X`: the final étale object of $X$.
--   - Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map: `alphaIso`, `betaIso`, `gamma` identify the stages of the final object; `mu q G j`: the map $\operatorname{Ext}^q(\mathbb Z[E_j],G)\to H^q(X_\infty,p^{*}G)$, compatible with transitions (`mu_res`), where `res E q G a` is restriction along a transition map $a$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_37.hex_37.Def_WeilConjectures_Etale_ProLimitBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global cohomology of a limit as a colimit: the comparison maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

/-- The final object of the small étale site. -/
abbrev topEt (X : Scheme.{u}) : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

section Isos

variable (i₀ : I)

lemma alphaInv_cond (l : Over i₀) :
    (Ed E).map l.hom ≫ (topEt (E.obj i₀).left).hom = 𝟙 _ ≫ (Ed E).map l.hom :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- Stages of the final object identified with the members of the system. -/
def alphaIso (l : Over i₀) : stageObj i₀ (topEt (E.obj i₀).left) l ≅ E.obj l.left where
  hom := MorphismProperty.Over.homMk (pullback.snd _ _) rfl trivial
  inv := MorphismProperty.Over.homMk (pullback.lift _ _ (alphaInv_cond i₀ l)) (by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ (E.obj l.left).hom = (E.obj l.left).hom
    rw [← Category.assoc, pullback.lift_snd]; exact Category.id_comp _) trivial
  hom_inv_id := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.snd _ _ ≫ pullback.lift _ _ (alphaInv_cond i₀ l) = 𝟙 _
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← pullback.condition]
      exact Category.comp_id _
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply MorphismProperty.Over.Hom.ext
    exact pullback.lift_snd _ _ _

lemma alphaIso_hom_left (l : Over i₀) :
    (alphaIso (E := E) i₀ l).hom.left = pullback.snd _ _ := rfl

lemma alpha_naturality {l₂ l : Over i₀} (b : l₂ ⟶ l) :
    stageHom i₀ (topEt (E.obj i₀).left) b ≫ (alphaIso i₀ l).hom =
      (alphaIso i₀ l₂).hom ≫ E.map b.left := by
  apply MorphismProperty.Over.Hom.ext
  change (stageD i₀ (topEt (E.obj i₀).left)).map b ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ (Ed E).map b.left
  exact pbDiagram_map_snd _ _ _ _ b

lemma betaInv_cond : c.π.app i₀ ≫ (topEt (E.obj i₀).left).hom = 𝟙 c.pt ≫ c.π.app i₀ :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The descended final object identified with the final object over the limit. -/
def betaIso : limObj (c := c) i₀ (topEt (E.obj i₀).left) ≅ topEt c.pt where
  hom := MorphismProperty.Over.homMk (pullback.snd _ _) (Category.comp_id _) trivial
  inv := MorphismProperty.Over.homMk (pullback.lift _ _ (betaInv_cond i₀)) (pullback.lift_snd _ _ _)
    trivial
  hom_inv_id := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.snd _ _ ≫ pullback.lift _ _ (betaInv_cond i₀) = 𝟙 _
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← pullback.condition]
      exact Category.comp_id _
    · rw [Category.assoc, pullback.lift_snd]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  inv_hom_id := by
    apply MorphismProperty.Over.Hom.ext
    exact pullback.lift_snd _ _ _

include hp in
lemma gamma_cond (j : I) : c.π.app j ≫ (E.obj j).hom = 𝟙 c.pt ≫ p := by
  rw [hp j, Category.id_comp]

/-- The section of a base-changed member given by the limit projection. -/
def gamma (j : I) : topEt c.pt ⟶ (smallEtaleBaseChange p).obj (E.obj j) :=
  MorphismProperty.Over.homMk (pullback.lift _ _ (gamma_cond p hp j)) (pullback.lift_snd _ _ _)
    trivial

lemma gamma_left_fst (j : I) :
    (gamma p hp j).left ≫ pullback.fst (E.obj j).hom p = c.π.app j := pullback.lift_fst _ _ _

lemma gamma_left_snd (j : I) :
    (gamma p hp j).left ≫ pullback.snd (E.obj j).hom p = 𝟙 _ := pullback.lift_snd _ _ _

lemma gamma_trans {j' j : I} (b : j' ⟶ j) :
    gamma p hp j' ≫ (smallEtaleBaseChange p).map (E.map b) = gamma p hp j := by
  apply MorphismProperty.Over.Hom.ext
  rw [MorphismProperty.Comma.comp_left]
  have h1 : ((smallEtaleBaseChange p).map (E.map b)).left ≫ pullback.fst (E.obj j).hom p =
      pullback.fst (E.obj j').hom p ≫ (E.map b).left := bc_map_fst _ _
  have h2 : ((smallEtaleBaseChange p).map (E.map b)).left ≫ pullback.snd (E.obj j).hom p =
      pullback.snd (E.obj j').hom p := bc_map_snd _ _
  apply pullback.hom_ext
  · rw [Category.assoc, h1, ← Category.assoc, gamma_left_fst, gamma_left_fst]
    exact c.w b
  · rw [Category.assoc, h2, gamma_left_snd, gamma_left_snd]

lemma gamma_eq (l : Over i₀) :
    (betaIso i₀).inv ≫ canon p hp i₀ (topEt (E.obj i₀).left) l ≫
      (smallEtaleBaseChange p).map (alphaIso i₀ l).hom = gamma p hp l.left := by
  apply MorphismProperty.Over.Hom.ext
  rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  have h1 : ((smallEtaleBaseChange p).map (alphaIso i₀ l).hom).left ≫
      pullback.fst (E.obj l.left).hom p =
        pullback.fst (stageObj i₀ (topEt (E.obj i₀).left) l).hom p ≫ (alphaIso i₀ l).hom.left :=
    bc_map_fst _ _
  have h2 : ((smallEtaleBaseChange p).map (alphaIso i₀ l).hom).left ≫
      pullback.snd (E.obj l.left).hom p =
        pullback.snd (stageObj i₀ (topEt (E.obj i₀).left) l).hom p := bc_map_snd _ _
  have hb : (betaIso (c := c) i₀).inv.left ≫ pullback.snd (topEt (E.obj i₀).left).hom (c.π.app i₀) =
      𝟙 _ := pullback.lift_snd _ _ _
  have hb' : (betaIso (c := c) i₀).inv.left ≫ pullback.fst (topEt (E.obj i₀).left).hom (c.π.app i₀) =
      c.π.app i₀ := pullback.lift_fst _ _ _
  have hπ : pbConeπ (topEt (E.obj i₀).left).hom (EdOver i₀) (fun j ↦ (Ed E).map j.hom)
      (c := c.whisker (Over.forget i₀)) (c.π.app i₀) (fun j ↦ c.w j.hom) l ≫
        pullback.snd (topEt (E.obj i₀).left).hom ((Ed E).map l.hom) =
      pullback.snd (topEt (E.obj i₀).left).hom (c.π.app i₀) ≫ c.π.app l.left :=
    pbConeπ_snd _ _ _ _ _ l
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, h1, ← Category.assoc (canon p hp i₀ _ l).left,
      canon_left_fst, gamma_left_fst, alphaIso_hom_left, ← Category.assoc, Category.assoc, hπ,
      ← Category.assoc, hb]
    exact Category.id_comp _
  · rw [Category.assoc, Category.assoc, h2, canon_left_snd, hb, gamma_left_snd]

end Isos

section Mu

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

/-- The comparison map from Ext on a member of the system to cohomology of the limit. -/
def mu (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (j : I) :
    Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q →+
      Ext (freeSheaf (Scheme.smallEtaleTopology c.pt) (topEt c.pt)) ((pstar p).obj G) q where
  toFun x := (Ext.mk₀ ((freeSheafFunctor _).map (gamma p hp j) ≫ (pFreeIso p (E.obj j)).inv)).comp
    (x.mapExactFunctor (pstar p)) (zero_add q)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add, Ext.comp_add]

lemma mu_apply (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (j : I) x :
    mu p hp q G j x = (Ext.mk₀ ((freeSheafFunctor _).map (gamma p hp j) ≫
      (pFreeIso p (E.obj j)).inv)).comp (x.mapExactFunctor (pstar p)) (zero_add q) := rfl

lemma mu_trans (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) {j' j : I}
    (b : j' ⟶ j) x :
    mu p hp q G j' ((Ext.mk₀ ((freeSheafFunctor _).map (E.map b))).comp x (zero_add q)) =
      mu p hp q G j x := by
  rw [mu_apply, mu_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc,
    leftAdjFreeIso_inv_naturality, ← Category.assoc, ← Functor.map_comp, gamma_trans]

variable (i₀ : I)

lemma mu_eq_cmp (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (l : Over i₀) x :
    mu p hp q G l.left x = (Ext.mk₀ ((freeSheafFunctor _).map (betaIso (c := c) i₀).inv)).comp
      (cmp p hp i₀ (topEt (E.obj i₀).left) q G l
        ((Ext.mk₀ ((freeSheafFunctor _).map (alphaIso i₀ l).hom)).comp x (zero_add q)))
      (zero_add q) := by
  rw [cmp_apply, mu_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, theta, Category.assoc, Category.assoc, leftAdjFreeIso_inv_naturality,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    gamma_eq]

variable (E) in

/-- Restriction of Ext classes along a transition map of the system. -/
def res (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) {j' j : I} (a : j' ⟶ j) :
    Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q →+
      Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j')) G q where
  toFun x := (Ext.mk₀ ((freeSheafFunctor _).map (E.map a))).comp x (zero_add q)
  map_zero' := by rw [Ext.comp_zero]
  map_add' x y := by rw [Ext.comp_add]

lemma res_apply (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) {j' j : I}
    (a : j' ⟶ j) x :
    res E q G a x = (Ext.mk₀ ((freeSheafFunctor _).map (E.map a))).comp x (zero_add q) := rfl

lemma mu_res (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) {j' j : I}
    (a : j' ⟶ j) x : mu p hp q G j' (res E q G a x) = mu p hp q G j x :=
  mu_trans p hp q G a x

end Mu

end WeilConjectures.Etale.ProLim


