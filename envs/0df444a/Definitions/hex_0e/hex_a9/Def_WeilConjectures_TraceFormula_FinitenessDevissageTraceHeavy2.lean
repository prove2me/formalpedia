-- Prove2me | Definitions.hex_0e.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:59.856785+00:00
-- url     : https://prove2.me/theorems/0ea94934-9dae-55ce-8050-a36c1942bb74
-- title:
--   The trace of a surjective finite étale cover is an epimorphism
-- statement:
--   For $p$ finite étale and surjective, `traceSC p L` is short exact (`shortExact_trace`), and stays so after extension by zero from the complement of a closed subscheme (`shortExact_shriek_trace`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bd.hex_dd.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy1
import Definitions.hex_d4.hex_f7.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace of a surjective finite étale cover is an epimorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {U U' : Scheme.{u}} (p : U' ⟶ U) [AlgebraicGeometry.Etale p] [IsFinite p]
  (L : SmallEtaleAbelianSheaf U)

theorem shortExact_trace (hp : Surjective p) : (traceSC p L).ShortExact := by
  have := epi_trace p hp L
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
    inferInstance this

theorem shortExact_shriek_trace {X D : Scheme.{u}} (i0 : D ⟶ X) [IsClosedImmersion i0]
    {p : U' ⟶ (openCompl i0).toScheme} [AlgebraicGeometry.Etale p] [IsFinite p]
    (hp : Surjective p) (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme) :
    ((traceSC p L).map (shriek (jCompl i0))).ShortExact := by
  have := shriek_preservesHomology (jCompl i0) i0 (openCompl_cover i0)
  have := shriek_preservesFiniteLimits (jCompl i0) i0 (openCompl_cover i0)
  have := epi_trace p hp L
  exact (shortExact_trace p L hp).map _

end WeilConjectures.TraceFormula.Finiteness


