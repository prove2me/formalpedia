-- Prove2me | Definitions.hex_1f.hex_3e.Def_WeilConjectures_Etale_ProEtaleLimitMorphisms
-- name    : WeilConjectures_Etale_ProEtaleLimitMorphisms
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:00:38.079882+00:00
-- url     : https://prove2.me/theorems/1f3ecc66-c141-4312-af09-b758189e84f6
-- title:
--   Cofiltered limits of étale schemes: morphisms between stages
-- statement:
--   Notation as for the stages of a cofiltered limit: $E\colon I\to Y_{\mathrm{et}}$ a small cofiltered diagram, $c$ a limit cone of schemes with apex $Y_\infty$ and structure map $p\colon Y_\infty\to Y$.
--
--   For $a\colon k\to j$ in $I$, an étale scheme $V'$ over $E_k$ and an étale scheme $V$ over $E_j$, a **descended morphism** is a morphism of schemes $\psi\colon V'\to V$ over $E_k\to E_j$.
--
--   It induces a morphism of the limits $V'\times_{E_k}Y_\infty\to V\times_{E_j}Y_\infty$ in the small étale site of $Y_\infty$, characterised by its two projections: it is $\psi$ on the first factor and the identity on $Y_\infty$.
--
--   The induced morphisms between the finite stages, and the compatibility with Kan extensions, are not in this bundle.
-- source:
--   No published statement was used; the setting is that of Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 51 (Lemma 51.2, tag 0EYL, p. 74). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension
import Definitions.hex_04.hex_30.Def_WeilConjectures_Etale_PullbackLimit
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cofiltered limits of étale schemes: morphisms between stages -/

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

/-- A morphism of schemes between étale schemes over two stages of the diagram, lying over the transition map between those stages. -/
structure DescHom {k j : I} (a : k ⟶ j) (V' : (E.obj k).left.Etale) (V : (E.obj j).left.Etale) where

  ψ : V'.left ⟶ V.left
  w : ψ ≫ V.hom = V'.hom ≫ (Ed E).map a

variable {k j : I} {a : k ⟶ j} {V' : (E.obj k).left.Etale} {V : (E.obj j).left.Etale}
  (d : DescHom a V' V)

lemma descLim_cond :
    (pullback.fst V'.hom (c.π.app k) ≫ d.ψ) ≫ V.hom = pullback.snd V'.hom (c.π.app k) ≫ c.π.app j := by
  rw [Category.assoc, d.w, ← Category.assoc, pullback.condition, Category.assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) (c.w a)

/-- The morphism between the limits of the stages induced by a descended morphism, in the small étale site of the limit scheme. -/
def descLim : limObj (c := c) k V' ⟶ limObj (c := c) j V :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst _ _ ≫ d.ψ) (pullback.snd _ _) (descLim_cond d))
    (pullback.lift_snd _ _ _) trivial

lemma descLim_left_fst :
    (descLim (c := c) d).left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ d.ψ :=
  pullback.lift_fst _ _ _

lemma descLim_left_snd :
    (descLim (c := c) d).left ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  [CompactSpace V.left] [QuasiSeparatedSpace V.left]
  [CompactSpace V'.left] [QuasiSeparatedSpace V'.left]
  (F : (Y.Etale)ᵒᵖ ⥤ Ab.{u + 1})

end WeilConjectures.Etale.ProLim


