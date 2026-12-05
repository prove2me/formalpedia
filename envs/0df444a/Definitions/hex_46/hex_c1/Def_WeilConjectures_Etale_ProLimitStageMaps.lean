-- Prove2me | Definitions.hex_46.hex_c1.Def_WeilConjectures_Etale_ProLimitStageMaps
-- name    : WeilConjectures_Etale_ProLimitStageMaps
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:43.983104+00:00
-- url     : https://prove2.me/theorems/46c1ab70-5688-5f86-b5aa-48dd5ce9c099
-- title:
--   Maps between stages induced by descended morphisms in a cofiltered limit of étale schemes
-- statement:
--   In the setting of `ProEtaleLimitKanExtension`: for a descended morphism $d:(k,V')\to(j,V)$ over $a:k\to j$ and stages $l\in\mathrm{Over}\,k$, $l'\in\mathrm{Over}\,j$ related by $t:l\to l'$ with $t\circ l'=l\circ a$, there is a map of stages $V'_l\to V_{l'}$ (`descStageGen`; the special case `descStageAt`), compatible with the projections from the limit (`limπ`, `descLim_π`) and with the left Kan extension; transition squares between stages are cartesian.
-- source:
--   Auxiliary statement of this formalization (standard étale cohomology (limits of schemes), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Maps between stages induced by descended morphisms in a cofiltered limit of étale schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)

variable {k j : I} {a : k ⟶ j} {V' : (E.obj k).left.Etale} {V : (E.obj j).left.Etale}
  (d : DescHom a V' V)

/-- The projection from the limit object to the stage `l`. -/
abbrev limπ (j : I) (V : (E.obj j).left.Etale) (l : Over j) :
    (limObj (c := c) j V).left ⟶ (stageD j V).obj l :=
  pbConeπ V.hom (EdOver j) (fun m ↦ (Ed E).map m.hom) (c := c.whisker (Over.forget j))
    (c.π.app j) (fun m ↦ c.w m.hom) l

section Gen

variable (l : Over k) (l' : Over j) (t : l.left ⟶ l'.left) (ht : t ≫ l'.hom = l.hom ≫ a)

include ht in
lemma descStageGen_cond :
    (pullback.fst V'.hom ((Ed E).map l.hom) ≫ d.ψ) ≫ V.hom =
      (pullback.snd V'.hom ((Ed E).map l.hom) ≫ (Ed E).map t) ≫ (Ed E).map l'.hom := by
  rw [Category.assoc, d.w, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ht]

/-- The map of stages `V'_l ⟶ V_{l'}` induced by a descended morphism. -/
def descStageGen : stageObj k V' l ⟶ stageObj j V l' :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ d.ψ) (pullback.snd _ _ ≫ (Ed E).map t)
      (descStageGen_cond d l l' t ht))
    (by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ (E.obj l'.left).hom =
        pullback.snd _ _ ≫ (E.obj l.left).hom
      rw [← Category.assoc, pullback.lift_snd, Category.assoc]
      exact congrArg (pullback.snd _ _ ≫ ·) (MorphismProperty.Over.w (E.map t))) trivial

lemma descStageGen_left_fst :
    (descStageGen d l l' t ht).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ d.ψ :=
  pullback.lift_fst _ _ _

lemma descStageGen_left_snd :
    (descStageGen d l l' t ht).left ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (Ed E).map t :=
  pullback.lift_snd _ _ _

lemma descLim_π :
    (descLim (c := c) d).left ≫ limπ (c := c) j V l' =
      limπ (c := c) k V' l ≫ (descStageGen d l l' t ht).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, pbConeπ_fst, descLim_left_fst, Category.assoc, descStageGen_left_fst,
      ← Category.assoc, pbConeπ_fst]
  · rw [Category.assoc, pbConeπ_snd, ← Category.assoc, descLim_left_snd, Category.assoc,
      descStageGen_left_snd, ← Category.assoc, pbConeπ_snd, Category.assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) (c.w t).symm

lemma descLim_canonGen :
    descLim (c := c) d ≫ canon p hp j V l' =
      canon p hp k V' l ≫ (smallEtaleBaseChange p).map (descStageGen d l l' t ht) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, Category.assoc,
      canon_left_fst, Category.assoc, bc_map_fst, ← Category.assoc, canon_left_fst]
    exact descLim_π d l l' t ht
  · rw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, Category.assoc,
      canon_left_snd, Category.assoc, bc_map_snd, canon_left_snd, descLim_left_snd]

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  [CompactSpace V.left] [QuasiSeparatedSpace V.left]
  [CompactSpace V'.left] [QuasiSeparatedSpace V'.left]
  (F : (Y.Etale)ᵒᵖ ⥤ Ab.{u + 1})

lemma ι_lanObjIso_inv_mapGen :
    colimit.ι (stageF p hp j V F) (op l') ≫ (lanObjIso hc p hp j V F).inv ≫
        ((smallEtaleBaseChange p).op.lan.obj F).map (descLim (c := c) d).op =
      F.map (descStageGen d l l' t ht).op ≫ colimit.ι (stageF p hp k V' F) (op l) ≫
        (lanObjIso hc p hp k V' F).inv := by
  rw [← Category.assoc, ι_lanObjIso_inv, ι_lanObjIso_inv, Category.assoc, ← Functor.map_comp,
    ← op_comp, descLim_canonGen p hp d l l' t ht, op_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (((smallEtaleBaseChange p).op.lanUnit.app F).naturality
    (descStageGen d l l' t ht).op).symm

end Gen

section At

variable (l' : Over j) (b' : l'.left ⟶ k) (h : b' ≫ a = l'.hom)

include h in
lemma at_cond : 𝟙 (Over.mk b').left ≫ l'.hom = (Over.mk b').hom ≫ a := by
  simp [h]

include h in

/-- The map of stages induced by a descended morphism, for the stage given by `b'`. -/
abbrev descStageAt : stageObj k V' (Over.mk b') ⟶ stageObj j V l' :=
  descStageGen d (Over.mk b') l' (𝟙 l'.left) (at_cond l' b' h)

include h in
lemma descStageAt_left_snd :
    (descStageAt d l' b' h).left ≫ pullback.snd _ _ = pullback.snd _ _ := by
  rw [descStageGen_left_snd]
  exact (congrArg (pullback.snd _ _ ≫ ·) ((Ed E).map_id l'.left)).trans (Category.comp_id _)

variable {l'₁ l'₂ : Over j} (g : l'₁ ⟶ l'₂) (b'₂ : l'₂.left ⟶ k) (h₂ : b'₂ ≫ a = l'₂.hom)

include h₂ in
lemma at_cond_trans : (g.left ≫ b'₂) ≫ a = l'₁.hom := by
  rw [Category.assoc, h₂, Over.w g]

end At

end WeilConjectures.Etale.ProLim


