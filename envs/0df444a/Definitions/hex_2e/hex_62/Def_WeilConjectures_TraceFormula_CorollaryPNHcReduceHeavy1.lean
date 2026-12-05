-- Prove2me | Definitions.hex_2e.hex_62.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy1
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:49:20.975169+00:00
-- url     : https://prove2.me/theorems/2e6271cc-93c0-5291-977b-6cf7f4422018
-- title:
--   Pushforward along an isomorphism is extension by zero
-- statement:
--   For an isomorphism of schemes $e:Y\cong Y'$, `pushforwardIsoShriek` identifies $e_*$ with $e_!$. Companion of `CorollaryPNHcReduce` holding this isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_15.hex_16.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy2
import Definitions.hex_1d.hex_3c.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduce

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along an isomorphism is extension by zero -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll WeilConjectures.TraceFormula.Additivity WeilConjectures.CurveTrace WeilConjectures.TraceFormula.ModEll.PNCd

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

/-- For an isomorphism `e`, pushforward along `e.hom` is extension by zero along `e.hom`. -/
def pushforwardIsoShriek {Y Y' : Scheme.{0}} (e : Y ≅ Y') :
    smallEtalePushforward e.hom ≅ shriek e.hom :=
  pushforwardInvIsoPullback e.symm ≪≫ (shriekIsoPullbackInv e).symm

section Compare

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] {X X' V T : Scheme.{0}} (p : X' ⟶ X)
  (hp : LocallyProjective Ω p) (k : T ⟶ X) [IsClosedImmersion k] (a : V ⟶ X')
  [IsOpenImmersion a] (b : V ⟶ (openCompl k).toScheme) [IsIso b]
  (hab : IsPullback a b p (jCompl k))

end Compare

variable (ℓ : ℕ)

end WeilConjectures.TraceFormula.ModEll.PNHc


