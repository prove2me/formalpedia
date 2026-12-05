-- Prove2me | Definitions.hex_b8.hex_0d.Def_WeilConjectures_Etale_ClosedLiftEq
-- name    : WeilConjectures_Etale_ClosedLiftEq
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:46:55.032816+00:00
-- url     : https://prove2.me/theorems/b80d9e77-1c37-432c-8b4b-a84257ac517e
-- title:
--   Agreement of morphisms near a closed subscheme
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes, $W\to Z$ étale, $V\to X$ a morphism, and $a,b\colon V\times_XZ\to W$ two morphisms over $Z$. Suppose $a$ and $b$ agree after composition with a morphism $p\colon T\to V\times_XZ$.
--
--   Then there is an open subscheme $O\subseteq V$ containing the image of $T$ in $V$ such that $a$ and $b$ agree after restriction to $O\times_XZ$. The morphism $V\to X$ is arbitrary (it need not be étale) and $T$ is any scheme.
--
--   The proof uses that the diagonal of the unramified morphism $W\to Z$ is an open immersion and that $V\times_XZ\to V$ is a topological embedding.
-- source:
--   No single published statement; the argument is the one used in the proof of Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 46.1 (tag 04FV), p. 68. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Agreement of morphisms near a closed subscheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

universe u

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

theorem exists_open_eq_of_comp_eq {W V : Scheme.{u}} (w : W ⟶ Z) [Etale w] (v : V ⟶ X)
    (a b : pullback v i ⟶ W) (ha : a ≫ w = pullback.snd v i) (hb : b ≫ w = pullback.snd v i)
    {T : Scheme.{u}} (p : T ⟶ pullback v i) (hp : p ≫ a = p ≫ b) :
    ∃ O : V.Opens, Set.range (p ≫ pullback.fst v i) ⊆ O ∧
      pullback.map (O.ι ≫ v) i v i O.ι (𝟙 Z) (𝟙 X) (by simp) (by simp) ≫ a =
        pullback.map (O.ι ≫ v) i v i O.ι (𝟙 Z) (𝟙 X) (by simp) (by simp) ≫ b := by
  let d := pullback.diagonal w
  let l := pullback.lift a b (ha.trans hb.symm)
  let e₁ := pullback.fst l d
  have hE : e₁ ≫ a = e₁ ≫ b := by
    have h₁ : e₁ ≫ a = pullback.snd l d := by
      have := congrArg (· ≫ pullback.fst w w) (pullback.condition (f := l) (g := d))
      simp only [Category.assoc, l, d, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id] at this
      exact this
    have h₂ : e₁ ≫ b = pullback.snd l d := by
      have := congrArg (· ≫ pullback.snd w w) (pullback.condition (f := l) (g := d))
      simp only [Category.assoc, l, d, pullback.lift_snd, pullback.diagonal_snd,
        Category.comp_id] at this
      exact this
    rw [h₁, h₂]
  have hpE : Set.range p ⊆ Set.range e₁ := by
    let q := pullback.lift (f := l) (g := d) p (p ≫ a) (by
      apply pullback.hom_ext
      · simp only [Category.assoc, l, d, pullback.lift_fst, pullback.diagonal_fst,
          Category.comp_id]
      · simp only [Category.assoc, l, d, pullback.lift_snd, pullback.diagonal_snd,
          Category.comp_id, hp])
    have : p = q ≫ e₁ := (pullback.lift_fst _ _ _).symm
    rw [this, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.image_subset_range _ _
  obtain ⟨t, ht, hte⟩ := (pullback.fst v i).isClosedEmbedding.isInducing.isOpen_iff.1
    e₁.isOpenEmbedding.isOpen_range
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have : p x ∈ Set.range e₁ := hpE ⟨x, rfl⟩
    rw [← hte] at this
    exact this
  · let m := pullback.map (Scheme.Opens.ι ⟨t, ht⟩ ≫ v) i v i (Scheme.Opens.ι ⟨t, ht⟩) (𝟙 Z)
      (𝟙 X) (by simp) (by simp)
    have hm : Set.range m ⊆ Set.range e₁ := by
      rintro _ ⟨x, rfl⟩
      rw [← hte]
      change (m ≫ pullback.fst v i) x ∈ t
      rw [pullback.lift_fst]
      change (Scheme.Opens.ι ⟨t, ht⟩) ((pullback.fst _ i) x) ∈ t
      exact (Scheme.Opens.range_ι (⟨t, ht⟩ : V.Opens)).subset ⟨_, rfl⟩
    have hfac := IsOpenImmersion.lift_fac e₁ m hm
    change m ≫ a = m ≫ b
    rw [← hfac, Category.assoc, Category.assoc, hE]

end WeilConjectures.Etale


