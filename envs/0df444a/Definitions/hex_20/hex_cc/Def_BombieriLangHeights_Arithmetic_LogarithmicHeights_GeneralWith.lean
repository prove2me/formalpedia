-- Prove2me | Definitions.hex_20.hex_cc.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_GeneralWith
-- name    : BombieriLangHeights_Arithmetic_LogarithmicHeights_GeneralWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:58.449144+00:00
-- url     : https://prove2.me/theorems/20cc4588-d138-55cd-b604-e47ef7a11474
-- title:
--   Logarithmic general-type height bound, parametrized by G
-- statement:
--   A Prop parametrized by $G$: for specialisations of a site of logarithmic general type, either a point is exceptional or its logarithmic height is bounded by a $G$-expression involving a count, the field degree and discriminant.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:354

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

def GeneralWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M),
  Data g B (fun _ => e) ![] → X.Size g → (∃ j, aeval X.x (B j) ≠ 0) → LogGeneral X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Common.Arithmetic.VojtaInequality.EffectiveForm.Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


