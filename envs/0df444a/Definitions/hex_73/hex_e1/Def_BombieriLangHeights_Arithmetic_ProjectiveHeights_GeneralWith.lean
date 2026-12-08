-- Prove2me | Definitions.hex_73.hex_e1.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_GeneralWith
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_GeneralWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:55.033922+00:00
-- url     : https://prove2.me/theorems/73e1e948-0f9f-52ca-b6d8-709b55a839f6
-- title:
--   General type height statement
-- statement:
--   Asserts that for sites of general type, specialisations over number fields are exceptional or have a height bounded in terms of degree and discriminant.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:317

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

def GeneralWith : Prop := ∀ (g M : ℕ) (X : Site M), M ≤ g → X.Size g → Common.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType ℚ X.K X.n →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Common.Arithmetic.VojtaInequality.EffectiveForm.Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


