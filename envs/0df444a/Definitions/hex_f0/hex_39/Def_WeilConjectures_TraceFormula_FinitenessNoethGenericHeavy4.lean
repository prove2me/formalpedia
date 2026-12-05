-- Prove2me | Definitions.hex_f0.hex_39.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy4
-- name    : WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:34.188456+00:00
-- url     : https://prove2.me/theorems/f0391f32-1d54-5eff-80d7-0d62c9b53b35
-- title:
--   Generic constancy descends along radicial base change
-- statement:
--   For a finite radicial $R\to B$ of domains, `AwayLcc` of the pullback of $G$ to $\mathbb P^1_B$ implies `AwayLcc G` (`awayLcc_of_awayLcc_bc_radicial`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9e.hex_67.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy1
import Definitions.hex_33.hex_93.Def_WeilConjectures_TraceFormula_FinitenessRadicialHenselHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic constancy descends along radicial base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

section Radicial

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem awayLcc_of_awayLcc_bc_radicial [IsDomain R] [IsDomain B]
    (hE : IsFiniteRadicialExt R B (ringExpChar R)) (G : SmallEtaleAbelianSheaf (P1 R))
    (h : AwayLcc ((smallEtalePullback (P1.bcMap R B)).obj G)) : AwayLcc G := by
  obtain ⟨b, hb, hB⟩ := h
  obtain ⟨c, hc, hcF⟩ := lcc_away_of_lcc_away_specExt hE hb
  refine ⟨c, hc, fun q ↦ hcF _ ?_⟩
  have := isIso_higherDirectImageBaseChange_P1_of_isFiniteRadicialExt hE q G
  exact (isFiniteLocallyConstant_iso ((smallEtalePullback (ιAway b)).mapIso
    (asIso (higherDirectImageBaseChange (P1.isPullback_bcMap R B) q G)).symm)).mp (hB q)

end Radicial

end WeilConjectures.TraceFormula.Finiteness


