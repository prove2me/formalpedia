-- Prove2me | Definitions.hex_c4.hex_ad.Def_WeilConjectures_Etale_GabberInduction
-- name    : WeilConjectures_Etale_GabberInduction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:28:52.515142+00:00
-- url     : https://prove2.me/theorems/c4ad2d34-d52a-54a0-b5dc-dacf4dd17c70
-- title:
--   Restriction maps on Ext groups along an exact functor
-- statement:
--   Let $R\colon\mathcal A\to\mathcal B$ be an exact functor between abelian categories with $\operatorname{Ext}$ groups, $O$ an object of $\mathcal A$, $O'$ one of $\mathcal B$, and $\tau\colon O'\to R(O)$.
--
--   The **restriction map** is the additive map $r_q\colon\operatorname{Ext}^q(O,F)\to\operatorname{Ext}^q(O',RF)$, $x\mapsto\tau\circ R(x)$. It is compatible with post-composition by a morphism $F\to F'$, and with boundary maps: for a short exact sequence $S$, $r_{q+1}(x\circ\delta_S)=r_q(x)\circ\delta_{R(S)}$.
--
--   For $\mathcal A$ and $\mathcal B$ the abelian étale sheaves on $X$ and on a closed subscheme $Z$, $R=i^*$ and $O$, $O'$ the constant sheaves $\mathbb Z$, this is the restriction $H^q(X,F)\to H^q(Z,F|_Z)$. The induction argument that uses these maps is not part of this bundle.
-- source:
--   The setting is that of the proof of Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI), p. 151; the statements of this bundle are formal and were not taken from a numbered statement. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction maps on Ext groups along an exact functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Gabber

universe w w' u u' v v'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasExt.{w} 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [HasExt.{w'} ℬ]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  {O : 𝒜} {O' : ℬ} (τ : O' ⟶ R.obj O)

/-- The restriction map `Ext^q(O, F) → Ext^q(O', R F)` sending `x` to the image of `x` under the exact functor `R` precomposed with `τ`. -/
def res (F : 𝒜) (q : ℕ) : Ext O F q →+ Ext O' (R.obj F) q where
  toFun x := (Ext.mk₀ τ).comp (x.mapExactFunctor R) (zero_add q)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add, Ext.comp_add]

lemma res_apply (F : 𝒜) (q : ℕ) (x : Ext O F q) :
    res R τ F q x = (Ext.mk₀ τ).comp (x.mapExactFunctor R) (zero_add q) := rfl

lemma res_comp_mk₀ {F F' : 𝒜} (φ : F ⟶ F') (q : ℕ) (x : Ext O F q) :
    res R τ F' q (x.comp (Ext.mk₀ φ) (add_zero q)) =
      (res R τ F q x).comp (Ext.mk₀ (R.map φ)) (add_zero q) := by
  rw [res_apply, res_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

lemma res_comp_extClass {S : ShortComplex 𝒜} (hS : S.ShortExact) (q : ℕ) (x : Ext O S.X₃ q) :
    res R τ S.X₁ (q + 1) (x.comp hS.extClass rfl) =
      (res R τ S.X₃ q x).comp (hS.map_of_exact R).extClass rfl := by
  rw [res_apply, res_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega)).symm

variable (T : 𝒜 → Prop)

end WeilConjectures.Gabber


