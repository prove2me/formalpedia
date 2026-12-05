-- Prove2me | Definitions.hex_cb.hex_fc.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:55.193084+00:00
-- url     : https://prove2.me/theorems/cbfc2a6c-89c4-5af3-8f07-69af02b97988
-- title:
--   Generic constancy is local on the base
-- statement:
--   For a domain $A$, $a_0\ne0$ and $G$ on $\mathbb P^1_A$, `AwayLcc` of the restriction of $G$ over $A_{a_0}$ implies `AwayLcc G` (`awayLcc_of_awayLcc_bc_away`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e4.hex_7f.Thm_WeilConjectures_TraceFormula_Finiteness_lcc_of_away_away
import Definitions.hex_4a.hex_dc.Def_WeilConjectures_Etale_BaseChangeEtaleHeavy
import Definitions.hex_76.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessNoethGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic constancy is local on the base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency.types false

theorem awayLcc_of_awayLcc_bc_away {A : Type} [CommRing A] [IsDomain A] {a0 : A} (ha0 : a0 ≠ 0)
    (G : SmallEtaleAbelianSheaf (P1 A))
    (h : AwayLcc ((smallEtalePullback (P1.bcMap A (Localization.Away a0))).obj G)) :
    AwayLcc G := by
  obtain ⟨b, hb, hB⟩ := h
  obtain ⟨c, hc, hcF⟩ := WeilConjectures.TraceFormula.Finiteness.lcc_of_away_away ha0 b hb
  refine ⟨c, hc, fun q ↦ hcF _ ?_⟩
  exact (isFiniteLocallyConstant_iso ((smallEtalePullback (ιAway b)).mapIso
    (asIso (higherDirectImageBaseChange (P1.isPullback_bcMap A _) q G)).symm)).mp (hB q)

end WeilConjectures.TraceFormula.Finiteness


