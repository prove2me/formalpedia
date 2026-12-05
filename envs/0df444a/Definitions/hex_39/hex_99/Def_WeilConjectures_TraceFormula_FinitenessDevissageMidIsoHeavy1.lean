-- Prove2me | Definitions.hex_39.hex_99.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:16.196553+00:00
-- url     : https://prove2.me/theorems/3999ccc0-bbdd-573b-aa50-1104c25ffad5
-- title:
--   The radicial extension of a localization
-- statement:
--   For radicial data `R` over $A_a$ ($a\ne0$), `R.A'` is a finite radicial extension of $A_a$ of exponent the exponential characteristic (`RadicialData.isFiniteRadicialExt`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_7c.hex_21.Thm_WeilConjectures_TraceFormula_Finiteness_RadicialData_injective_algebraMap
import Definitions.hex_44.hex_fe.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The radicial extension of a localization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

theorem RadicialData.isFiniteRadicialExt {K : Type} [Field K] {A : Type} [CommRing A]
    [IsDomain A] [Algebra K A] {a : A} (R : RadicialData K A a) (ha : a ≠ 0) :
    IsFiniteRadicialExt (Localization.Away a) R.A' (ringExpChar (Localization.Away a)) := by
  refine ⟨R.finite, (WeilConjectures.TraceFormula.Finiteness.RadicialData.injective_algebraMap R) ha, fun b ↦ ?_⟩
  rw [ringExpChar_eq_of_injective (algebraMap A (Localization.Away a))
    (IsLocalization.injective (Localization.Away a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha))]
  exact R.pow_mem b

end WeilConjectures.TraceFormula.Finiteness


