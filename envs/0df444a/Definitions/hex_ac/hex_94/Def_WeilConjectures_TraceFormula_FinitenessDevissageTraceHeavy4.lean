-- Prove2me | Definitions.hex_ac.hex_94.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:35.289355+00:00
-- url     : https://prove2.me/theorems/ac94e4dc-cd1c-52a6-9de4-3a8d33caec50
-- title:
--   The kernel of the trace is locally constant
-- statement:
--   For $p$ finite étale and $L$ finite locally constant, $\ker(\mathrm{tr}:p_*p^*L\to L)$ is finite locally constant (`lcc_kernel_trace`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (finite locally constant sheaves are represented by finite étale schemes). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement
import Definitions.hex_2d.hex_23.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy3
import Definitions.hex_81.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The kernel of the trace is locally constant -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {U U' : Scheme.{u}} (p : U' ⟶ U) [AlgebraicGeometry.Etale p] [IsFinite p]
  (L : SmallEtaleAbelianSheaf U)

theorem lcc_kernel_trace (hL : IsFiniteLocallyConstant L) :
    IsFiniteLocallyConstant (kernel (trace p L)) :=
  isFiniteLocallyConstant_kernel _ (lcc_pushforward_restr p L hL) hL

end WeilConjectures.TraceFormula.Finiteness


