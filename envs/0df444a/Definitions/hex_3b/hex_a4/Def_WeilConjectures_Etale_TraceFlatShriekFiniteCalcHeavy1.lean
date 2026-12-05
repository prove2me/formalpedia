-- Prove2me | Definitions.hex_3b.hex_a4.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy1
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:38:24.00247+00:00
-- url     : https://prove2.me/theorems/3ba48e9e-e145-57a5-878f-36af1c6c67c3
-- title:
--   Stalks of finite pushforwards under base change
-- statement:
--   For a cartesian square $P=V\times_XC$ with $f:C\to X$ finite and a geometric point $u$ of $V$, the stalk components of $f_*G$ and of $p_*b^{*}G$ correspond under the base change map and the stalk isomorphisms of pullbacks (`finiteBaseChange_stalkMap`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_99.hex_d9.Thm_WeilConjectures_Etale_stalkHom_bcMap
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of finite pushforwards under base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

set_option backward.isDefEq.respectTransparency.types false in
lemma finiteBaseChange_stalkMap (G : SmallEtaleAbelianSheaf C) (t : FibPt p u) :
    (sheafFiberPullbackIso g u).hom.app ((smallEtalePushforward f).obj G) ≫
      (Scheme.pointSmallEtale u).sheafFiber.map ((bcMap h).app G) ≫
      stalkMap p u ((smallEtalePullback b).obj G) t =
    stalkMap f (u ≫ g) G (fibPtEquiv h u t) ≫
      (sheafFiberPullbackIso b t.val).hom.app G := by
  refine ConcreteCategory.hom_ext _ _ (fun z ↦ ?_)
  change stalkHom p u ((smallEtalePullback b).obj G)
    ((Scheme.pointSmallEtale u).sheafFiber.map ((bcMap h).app G)
      ((sheafFiberPullbackIso g u).hom.app ((smallEtalePushforward f).obj G) z)) t =
    (sheafFiberPullbackIso b t.val).hom.app G (stalkHom f (u ≫ g) G z (fibPtEquiv h u t))
  exact WeilConjectures.Etale.stalkHom_bcMap h u G z t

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


