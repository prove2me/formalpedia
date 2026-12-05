-- Prove2me | Definitions.hex_0e.hex_52.Def_WeilConjectures_TraceFormula_FinitenessRadPushMain
-- name    : WeilConjectures_TraceFormula_FinitenessRadPushMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:06:54.589137+00:00
-- url     : https://prove2.me/theorems/0e521c12-4c26-5179-9cfa-8c28139c7126
-- title:
--   Constant sheaves along universal homeomorphisms
-- statement:
--   For $h$ integral, universally injective and surjective, `constIsoPushforwardConst`: the constant sheaf $M$ is $h_*$ of the constant sheaf $M$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_ec.Def_WeilConjectures_TraceFormula_FinitenessRadPushAlg
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant sheaves along universal homeomorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Push

variable {V' V : Scheme.{u}} (h : V' ⟶ V)

/-- The constant sheaf `M` is the pushforward of the constant sheaf `M` along a universal homeomorphism. -/
def constIsoPushforwardConst [IsIntegralHom h] [UniversallyInjective h] [Surjective h]
    (M : Ab.{u + 1}) : constSh V M ≅ (smallEtalePushforward h).obj (constSh V' M) :=
  asIso ((smallEtalePullbackPushforwardAdjunction h).unit.app (constSh V M)) ≪≫
    (smallEtalePushforward h).mapIso ((smallEtalePullbackConstantIso h).app M)

end Push

end WeilConjectures.TraceFormula.Finiteness


