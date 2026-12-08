-- Prove2me | Definitions.hex_32.hex_97.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_LevelWith
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_LevelWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:31.811003+00:00
-- url     : https://prove2.me/theorems/32971891-31c3-56e4-b6fe-93a66bf3fc22
-- title:
--   Level statement for projective heights
-- statement:
--   Asserts, for bounded data and sections, that specialisations over number fields are exceptional or have a logarithmic height bounded using a counting function.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:311

import Mathlib
import Definitions.hex_04.hex_be.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Data
import Definitions.hex_88.hex_5d.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site_IsSection
import Definitions.hex_1c.hex_da.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site_Size
import Definitions.hex_aa.hex_85.Def_BombieriLangHeights_Arithmetic_HeightTransfer_count
import Definitions.hex_27.hex_32.Def_BombieriLangHeights_Arithmetic_VojtaInequality_EffectiveForm_Specialises

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ProjectiveHeights
open MvPolynomial NumberField Module Height VojtaInequality.EffectiveForm HeightTransfer
variable (G : ℕ → ℕ)

def LevelWith : Prop := ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M)
  (f : Fin (X.n + 1) → X.K), Data g B e ![] → X.Size g → 0 < m → m ≤ g → (∃ j, aeval X.x (B j) ≠ 0) →
  (∀ i, X.IsSection B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Common.Arithmetic.VojtaInequality.EffectiveForm.Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


