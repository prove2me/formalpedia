-- Prove2me | Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
-- name    : WeilConjectures_Etale_ClosedComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:41:15.363054+00:00
-- url     : https://prove2.me/theorems/b7d810bb-b75c-49ae-95c2-00d1e6bf9e66
-- title:
--   Vanishing of mixed restrictions for disjoint images
-- statement:
--   Let $j\colon U\to X$ be an étale morphism and $i\colon Z\to X$ a morphism of schemes such that $U\times_XZ$ is empty.
--
--   - An abelian étale sheaf vanishes on every empty object of the small étale site.
--   - $j^*i_*G=0$ for every abelian étale sheaf $G$ on $Z$.
--   - By adjunction, $i^*j_!F=0$ for every abelian étale sheaf $F$ on $U$.
--
--   All statements are proved in this bundle.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 46.4 (tag 04CA), p. 69, and Lemma 70.4 (tag 0F70), p. 114, where these vanishings are used for a closed subscheme and its open complement. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of mixed restrictions for disjoint images -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

lemma bot_mem_of_isEmpty {X : Scheme.{u}} (W : X.Etale) [IsEmpty W.left] :
    ⊥ ∈ smallEtaleSiteTopology X W := by
  have h := (Scheme.ofArrows_mem_smallEtaleTopology_iff (W := W) (ι := PEmpty.{1})
    (Z := fun e ↦ e.elim) (fun e ↦ e.elim)).2 (by
      ext w; exact (IsEmpty.false w).elim)
  convert h
  ext V g
  simp only [Sieve.bot_apply, false_iff]
  rintro ⟨_, _, _, ⟨e⟩, _⟩
  exact e.elim

lemma isZero_obj_of_isEmpty {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X) (W : X.Etale)
    [IsEmpty W.left] : IsZero (F.obj.obj (op W)) :=
  (F.isTerminalOfBotCover W (bot_mem_of_isEmpty W)).isZero

lemma isZero_of_isZero_obj {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X)
    (h : ∀ W : X.Etale, IsZero (F.obj.obj (op W))) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply (sheafToPresheaf _ _).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact (Functor.isZero _ fun W ↦ h W.unop).eq_of_src _ _

variable {U Z X : Scheme.{u}} (j : U ⟶ X) [Etale j] (i : Z ⟶ X)
variable [IsEmpty ↑(pullback j i)]

omit [Etale j] in
lemma isEmpty_pullback_comp {A : Scheme.{u}} (a : A ⟶ U) : IsEmpty ↑(pullback (a ≫ j) i) :=
  Function.isEmpty ⇑(pullback.map (a ≫ j) i j i a (𝟙 Z) (𝟙 X) (by simp) (by simp))

lemma isZero_restr_pushforward (G : SmallEtaleAbelianSheaf Z) :
    IsZero ((restr j).obj ((smallEtalePushforward i).obj G)) := by
  apply isZero_of_isZero_obj
  intro W
  have : IsEmpty ((smallEtaleBaseChange i).obj ((etaleMap j).obj W)).left :=
    isEmpty_pullback_comp j i W.hom
  exact @isZero_obj_of_isEmpty _ G _ this

lemma isZero_pullback_shriek (F : SmallEtaleAbelianSheaf U) :
    IsZero ((smallEtalePullback i).obj ((shriek j).obj F)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((smallEtalePullbackPushforwardAdjunction i).homEquiv _ _).injective
  apply ((shriekAdj j).homEquiv _ _).injective
  exact (isZero_restr_pushforward j i _).eq_of_tgt _ _

end WeilConjectures.Etale


