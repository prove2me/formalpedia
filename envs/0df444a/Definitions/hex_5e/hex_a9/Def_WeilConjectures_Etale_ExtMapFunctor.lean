-- Prove2me | Definitions.hex_5e.hex_a9.Def_WeilConjectures_Etale_ExtMapFunctor
-- name    : WeilConjectures_Etale_ExtMapFunctor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:13.674532+00:00
-- url     : https://prove2.me/theorems/5ea9e1e5-575c-51ed-84bb-1ee36b7ef2de
-- title:
--   Exact functors on Ext groups: composition
-- statement:
--   Let $C$, $D$, $E$ be abelian categories with $\operatorname{Ext}$ groups, $C$ and $D$ having enough injectives where needed.
--
--   - For $Y$ in $C$, the sequence $0\to Y\to I(Y)\to I(Y)/Y\to0$, with $I(Y)$ the chosen injective hull, is short exact, and every class in $\operatorname{Ext}^{n+1}(X,Y)$ is the composite of a class in $\operatorname{Ext}^n(X,I(Y)/Y)$ with the class of this sequence.
--   - For exact functors $F\colon C\to D$ and $G\colon D\to E$, the map induced on $\operatorname{Ext}$ by $G\circ F$ is the composite of the maps induced by $F$ and by $G$.
-- source:
--   Standard homological algebra; no single published statement was used. `Ext.mapExactFunctor`: Mathlib. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exact functors on Ext groups: composition -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.ExtMap

universe w w' w'' u u' u'' v v' v''

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]

/-- The short complex `Y ⟶ I(Y) ⟶ I(Y)/Y` attached to the chosen embedding of `Y` into an injective object. -/
abbrev injSeq [EnoughInjectives C] (Y : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι Y) (cokernel.π _) (cokernel.condition _)

lemma injSeq_shortExact [EnoughInjectives C] (Y : C) : (injSeq Y).ShortExact where
  exact := ShortComplex.exact_cokernel _

lemma exists_comp_extClass [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y (n + 1)) :
    ∃ x' : Ext X (cokernel (Injective.ι Y)) n,
      x'.comp (injSeq_shortExact Y).extClass rfl = x :=
  Ext.covariant_sequence_exact₁ X (injSeq_shortExact Y) x (Ext.eq_zero_of_injective _) rfl

variable (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem mapExactFunctor_comp_functor [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (F ⋙ G) = (x.mapExactFunctor F).mapExactFunctor G := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, ih x',
      Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    exact congrArg (fun t ↦ ((x'.mapExactFunctor F).mapExactFunctor G).comp t rfl)
      (Ext.mapExactFunctor_extClass G ((injSeq_shortExact Y).map_of_exact F)).symm

end WeilConjectures.ExtMap


