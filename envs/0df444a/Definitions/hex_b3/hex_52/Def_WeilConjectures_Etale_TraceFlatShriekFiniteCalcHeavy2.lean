-- Prove2me | Definitions.hex_b3.hex_52.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:35:10.728259+00:00
-- url     : https://prove2.me/theorems/b3528e3d-f496-5f8b-950e-63738b6a0cf6
-- title:
--   Stalk component at a unique fibre point is an isomorphism
-- statement:
--   If a finite $f:P\to V$ has a unique fibre point $t$ over a geometric point $u$, the stalk component of $f_*G$ at $t$ is an isomorphism (private lemma). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_f9.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy2
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalk component at a unique fibre point is an isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end Square

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "s" => u ≫ (a ≫ f)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

set_option backward.isDefEq.respectTransparency.types false in
private theorem isIso_stalkMap_of_unique {P : Scheme.{0}} (f : P ⟶ V) [IsFinite f]
    (G : SmallEtaleAbelianSheaf P) (t : FibPt f u) (ht : ∀ v : FibPt f u, v = t) :
    IsIso (stalkMap f u G t) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let E := stalkEquiv (f := f) (s := u) G
  change Function.Bijective (fun z ↦ E z t)
  refine (show Function.Bijective (fun z : (∀ v : FibPt f u,
      ToType ((Scheme.pointSmallEtale v.val).sheafFiber.obj G)) ↦ z t) from ?_).comp E.bijective
  constructor
  · intro x y h
    funext v
    cases ht v
    exact h
  · intro y
    exact ⟨fun v ↦ (ht v).symm ▸ y, by simp⟩

section Section

variable {P : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (hd : d ≫ p = 𝟙 V)

end Section
end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

variable (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)


end WeilConjectures.Etale.TraceFlat


