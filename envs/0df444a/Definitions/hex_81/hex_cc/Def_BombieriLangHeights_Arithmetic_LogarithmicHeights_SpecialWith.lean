-- Prove2me | Definitions.hex_81.hex_cc.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_SpecialWith
-- name    : BombieriLangHeights_Arithmetic_LogarithmicHeights_SpecialWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:58.723895+00:00
-- url     : https://prove2.me/theorems/81cc1bfb-d05b-594b-98e9-7d885da6d326
-- title:
--   Logarithmic special height bound, parametrized by G
-- statement:
--   A Prop parametrized by $G$: a number field point either has height bounded in terms of a count, degree and discriminant, or specialises from a sized site that is not of logarithmic general type.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:359

import Mathlib
import Definitions.hex_04.hex_be.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Data
import Definitions.hex_1c.hex_da.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site_Size
import Definitions.hex_aa.hex_85.Def_BombieriLangHeights_Arithmetic_HeightTransfer_count
import Definitions.hex_3a.hex_c7.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_LogGeneral
import Definitions.hex_27.hex_32.Def_BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_Specialises

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.LogarithmicHeights
open MvPolynomial NumberField Module Height VojtaInequality.EffectiveForm HeightTransfer Hyperbolic
variable (G : ℕ → ℕ)

def SpecialWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), Data g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : Site M, 0 < X.n ∧ X.Size (G g) ∧ Specialises X.x y ∧
        (∀ ρ, Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ LogGeneral X B e


