-- Prove2me | Definitions.hex_3f.hex_e0.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_SpecialWith
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_SpecialWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:30.441552+00:00
-- url     : https://prove2.me/theorems/3fe0bac8-9c8a-5767-8c5d-ff559f385f64
-- title:
--   Special points bound, parametrized by G
-- statement:
--   A Prop parametrized by a bound function $G$: every number field point $y$ with $y_0=1$ either has logarithmic height at most a $G$-bound in terms of degree and discriminant, or specialises from a sized site whose polynomial relations carry over and which is not of general type.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:321

import Mathlib
import Definitions.hex_1c.hex_da.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site_Size
import Definitions.hex_27.hex_32.Def_BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_Specialises
import Definitions.hex_43.hex_c9.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsGeneralType

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ProjectiveHeights
open MvPolynomial NumberField Module Height VojtaInequality.EffectiveForm HeightTransfer
variable (G : ℕ → ℕ)

def SpecialWith : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
  logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : Site M, 0 < X.n ∧ X.Size (G g) ∧
    Specialises X.x y ∧ (∀ ρ, Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ Common.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType ℚ X.K X.n


