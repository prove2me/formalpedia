-- Prove2me | Definitions.hex_ee.hex_41.Def_SzpiroConjecture_OverRationals
-- name    : SzpiroConjecture_OverRationals
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:17.94248+00:00
-- url     : https://prove2.me/theorems/ee41e3bb-219b-5293-8819-09a6843d2194
-- title:
--   Szpiro inequality over the rationals
-- statement:
--   For globally minimal integral Weierstrass curves with nonzero discriminant, a bound of $\max(|c_4|^3, c_6^2, 1728|\Delta|)$ by the twelfth power of a size root of the conductor.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:181

import Mathlib
import Definitions.hex_f7.hex_c6.Def_Common_Arithmetic_ExplicitConstantsForm_integerConstant
import Definitions.hex_55.hex_dc.Def_Common_Corollaries_IsGloballyMinimal
import Definitions.hex_f8.hex_b5.Def_SzpiroConjecture_Corollaries_ConductorCount_conductor
import Definitions.hex_94.hex_12.Def_SzpiroConjecture_Corollaries_sizeRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture

open Corollaries Corollaries.ConductorCount Real in
def OverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : Common.Corollaries.IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Common.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12


