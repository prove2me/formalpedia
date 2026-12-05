-- Prove2me | Definitions.hex_9f.hex_40.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy3
-- name    : WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:11:37.535181+00:00
-- url     : https://prove2.me/theorems/9f40e68c-4bee-582a-8cf7-1466b7487db7
-- title:
--   Pushforward along a purely inseparable map preserves local constancy
-- statement:
--   For a purely inseparable factor $\beta$ with étale-local lifting, $(\operatorname{Spec}\beta)_*$ preserves finite locally constant sheaves (`isFiniteLocallyConstant_pushforward_of_isPurelyInsepFactor`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_08.hex_ec.Thm_WeilConjectures_TraceFormula_Finiteness_surjective_SpecMap_of_isPurelyInsepFactor
import Theorems.hex_66.hex_01.Thm_WeilConjectures_TraceFormula_Finiteness_universallyInjective_SpecMap_of_isPurelyInsepFactor
import Definitions.hex_7d.hex_98.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along a purely inseparable map preserves local constancy -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem isFiniteLocallyConstant_pushforward_of_isPurelyInsepFactor {C D : CommRingCat.{u}}
    (β : C ⟶ D) (hβ : IsPurelyInsepFactor β) (hL : EtaleLocalLiftHyp (Spec.map β))
    (G : SmallEtaleAbelianSheaf (Spec D)) (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant ((smallEtalePushforward (Spec.map β)).obj G) := by
  have := isFinite_SpecMap_of_isPurelyInsepFactor hβ
  have := WeilConjectures.TraceFormula.Finiteness.universallyInjective_SpecMap_of_isPurelyInsepFactor hβ
  have := WeilConjectures.TraceFormula.Finiteness.surjective_SpecMap_of_isPurelyInsepFactor hβ
  exact isFiniteLocallyConstant_pushforward_univHomeo _ hL G hG

end WeilConjectures.TraceFormula.Finiteness


