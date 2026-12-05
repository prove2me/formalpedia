-- Prove2me | Definitions.hex_8c.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessRadicialConstr
-- name    : WeilConjectures_TraceFormula_FinitenessRadicialConstr
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:53:45.93077+00:00
-- url     : https://prove2.me/theorems/8c2bacde-44a0-5efe-8ce8-8e554b6d03c7
-- title:
--   Universal étale-local lifting and reduced subschemes
-- statement:
--   `UnivEtaleLocalLiftHyp h`: every base change of $h$ satisfies `EtaleLocalLiftHyp`. The reduced subscheme of a scheme is reduced and surjects onto it (instances).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_43.hex_2e.Def_WeilConjectures_TraceFormula_FinitenessRadicialLcc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Universal étale-local lifting and reduced subschemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Every base change of `h` has the étale-local lifting property. -/
def UnivEtaleLocalLiftHyp {V' V : Scheme.{u}} (h : V' ⟶ V) : Prop :=
  ∀ ⦃T T' : Scheme.{u}⦄ (a : T ⟶ V) (b : T' ⟶ T) (c : T' ⟶ V'), IsPullback c b h a →
    EtaleLocalLiftHyp b

/-- The reduced subscheme is reduced. Registered as an instance. -/
instance isReduced_nilradical_subscheme (X : Scheme.{u}) : IsReduced X.nilradical.subscheme := by
  have (U : X.affineOpens) : IsReduced (Spec (.of (Γ(X, U) ⧸ X.nilradical.ideal U))) := by
    have : _root_.IsReduced (Γ(X, U) ⧸ X.nilradical.ideal U) :=
      (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
    infer_instance
  exact @IsReduced.of_openCover _ X.nilradical.subschemeCover.openCover (fun i ↦ this i)

/-- The reduced subscheme maps onto the scheme. Registered as an instance. -/
instance surjective_nilradical_subschemeι (X : Scheme.{u}) :
    Surjective X.nilradical.subschemeι := by
  refine ⟨fun x ↦ ?_⟩
  have : x ∈ Set.range X.nilradical.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.support_nilradical]
    trivial
  exact this

variable {V' V : Scheme.{0}} (h : V' ⟶ V) [IsIntegralHom h] [UniversallyInjective h]
  [Surjective h]

end WeilConjectures.TraceFormula.Finiteness


