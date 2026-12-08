-- Prove2me | Definitions.hex_fb.hex_0c.Def_SzpiroConjectureSharp_OverRationals
-- name    : SzpiroConjectureSharp_OverRationals
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:08.910475+00:00
-- url     : https://prove2.me/theorems/fb0cdb13-4848-5486-8c0f-04aafe93a21c
-- title:
--   Sharp Szpiro inequalities over the rationals
-- statement:
--   For globally minimal integral curves, bounds $\max(|c_4|^3,c_6^2,1728|\Delta|)$, the Faltings height, and the Tamagawa product in terms of a size root of the conductor.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:241

import Mathlib
import Definitions.hex_f7.hex_c6.Def_Common_Arithmetic_ExplicitConstantsForm_integerConstant
import Definitions.hex_55.hex_dc.Def_Common_Corollaries_IsGloballyMinimal
import Definitions.hex_e3.hex_b2.Def_SzpiroConjectureSharp_Corollaries_faltingsHeightInt
import Definitions.hex_eb.hex_c5.Def_SzpiroConjectureSharp_Corollaries_sizeRoot
import Definitions.hex_f3.hex_cd.Def_SzpiroConjectureSharp_Corollaries_tamagawaProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp

open Corollaries Corollaries.ConductorCount Real in
def OverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : Common.Corollaries.IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Common.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ faltingsHeightInt W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ)


