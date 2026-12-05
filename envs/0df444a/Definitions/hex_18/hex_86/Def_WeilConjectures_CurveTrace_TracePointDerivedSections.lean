-- Prove2me | Definitions.hex_18.hex_86.Def_WeilConjectures_CurveTrace_TracePointDerivedSections
-- name    : WeilConjectures_CurveTrace_TracePointDerivedSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:05:53.771273+00:00
-- url     : https://prove2.me/theorems/1886a5c9-6dcb-5a4c-bee7-05950d219170
-- title:
--   Sections and stalks for the point terms
-- statement:
--   `nativeSectionsLinearEquiv S`: global sections of a sheaf of $\mathbb Z/n$-modules as the corresponding module; `shriekPullStalkIso`: the stalk of $i_!\pi^{*}F$ at a point of the open $V$ is the stalk of $F$ at its image.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1): $f^{-1}$ is exact and $(f^{-1}G)_{\bar x}=G_{f(\bar x)}$, p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections and stalks for the point terms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open WeilConjectures.CurveTrace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Point

variable (n : ℕ) {Y : Scheme.{0}}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Global sections of a `ZMod n`-module sheaf as a `ZMod n`-module. -/
def nativeSectionsLinearEquiv (S : Sheaves Y n) :
    (nativeSections Y n).obj S ≃ₗ[ZMod n]
      finitePointSectionsModule ((forgetFunctor Y n).obj S) n (forget_killed Y n S) :=
  let a : (nativeSections Y n).obj S ≃+
      finitePointSectionsModule ((forgetFunctor Y n).obj S) n (forget_killed Y n S) :=
    ((nativeSectionsForgetToHomIso Y n).app S).addCommGroupIsoToAddEquiv
  { toAddEquiv := a, map_smul' := ZMod.map_smul a.toAddMonoidHom }

end Point

section Stalk

variable (n : ℕ) {V Y W : Scheme.{0}} (i : V ⟶ Y) [IsOpenImmersion i] (π : V ⟶ W)

local instance pointSmallEtale_fiber_additive {T : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) : (sf (Scheme.pointSmallEtale s)).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The stalk of an extended pullback at a point of the open. -/
def shriekPullStalkIso {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ V)
    (F : Sheaves W n) :
    (sf (Scheme.pointSmallEtale (t ≫ i))).obj
        ((forgetFunctor Y n).obj ((nativeShriek i n).obj ((coefficientPullback n π).obj F))) ≅
      (sf (Scheme.pointSmallEtale (t ≫ π))).obj ((forgetFunctor W n).obj F) :=
  (sf (Scheme.pointSmallEtale (t ≫ i))).mapIso ((nativeShriekForgetIso i n).app _) ≪≫
    (sheafFiberPullbackIso i t).app _ ≪≫
    (sf (Scheme.pointSmallEtale t)).mapIso
      (((restrIsoPullback i).app _).symm ≪≫ (asIso ((shriekAdj i).unit.app _)).symm ≪≫
        (coefficientPullbackForgetIso n π).app F) ≪≫
    ((sheafFiberPullbackIso π t).app _).symm

end Stalk

end WeilConjectures.CurveTrace.Trace


