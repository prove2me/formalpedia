-- Prove2me | Definitions.hex_2d.hex_23.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy3
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:42:28.429372+00:00
-- url     : https://prove2.me/theorems/2d23c453-5b93-53ae-92da-9d3097ba2463
-- title:
--   Finite étale pushforward preserves local constancy
-- statement:
--   For $p$ finite étale and $L$ finite locally constant, $p_*p^*L$ is finite locally constant (`lcc_pushforward_restr`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (finite locally constant sheaves are represented by finite étale schemes). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace
import Definitions.hex_d8.hex_dc.Def_WeilConjectures_Etale_FiniteEtaleSplittingHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite étale pushforward preserves local constancy -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {U U' : Scheme.{u}} (p : U' ⟶ U) [AlgebraicGeometry.Etale p] [IsFinite p]
  (L : SmallEtaleAbelianSheaf U)

theorem lcc_pushforward_restr (hL : IsFiniteLocallyConstant L) :
    IsFiniteLocallyConstant ((smallEtalePushforward p).obj ((restr p).obj L)) :=
  isFiniteLocallyConstant_pushforward_finiteEtale p
    ((isFiniteLocallyConstant_iso ((restrIsoPullback p).app L)).mpr
      (isFiniteLocallyConstant_pullback p hL))

end WeilConjectures.TraceFormula.Finiteness


