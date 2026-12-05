-- Prove2me | Definitions.hex_ee.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessSteinGenIntegralHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessSteinGenIntegralHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:09.828515+00:00
-- url     : https://prove2.me/theorems/eee71249-5506-5b2d-8981-920b349c8d39
-- title:
--   The normalized cover is integral
-- statement:
--   For radicial data over $A_a$ with $A'$ noetherian, `XB` is integral (`isIntegral_XB`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_cb.hex_e6.Thm_WeilConjectures_TraceFormula_Finiteness_isIntegral_U_primeB
import Definitions.hex_eb.hex_43.Def_WeilConjectures_TraceFormula_FinitenessSteinGenIntegral

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The normalized cover is integral -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] [IsDomain A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A)
  [IsClosedImmersion i0] {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]
  [Etale p] [IsIntegral U']

variable {K : Type} [Field K] [Algebra K A]

theorem isIntegral_XB {a : A} (ha : a ≠ 0) (R' : RadicialData K A a) [IsNoetherianRing R'.A'] :
    AlgebraicGeometry.IsIntegral (XB i0 p R'.A') := by
  have := WeilConjectures.TraceFormula.Finiteness.isIntegral_U_primeB i0 p ha R'
  infer_instance

end WeilConjectures.TraceFormula.Finiteness


