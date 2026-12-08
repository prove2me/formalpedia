-- Prove2me | Definitions.hex_28.hex_f2.Def_BombieriLangHypersurface_Arithmetic_ProjectiveHeights_GeneralOver
-- name    : BombieriLangHypersurface_Arithmetic_ProjectiveHeights_GeneralOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:40.675215+00:00
-- url     : https://prove2.me/theorems/28f2156f-249a-58ef-96d3-ec3950bfd241
-- title:
--   General-type height statement over a variety
-- statement:
--   A Prop parametrized by $G$: for sized data on a projective variety of general type over a number field, a height bound holds.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:143

import Mathlib
import Definitions.hex_fd.hex_2d.Def_BombieriLangHypersurface_Arithmetic_DivisorialModels_OneHypersurface
import Definitions.hex_43.hex_c9.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsGeneralType

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.ProjectiveHeights
open NumberField Module MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.SchemeSetting

def GeneralOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t (w o)) →
      Common.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint x →
        x b = 0 ∨ (Common.Arithmetic.VojtaInequality.EffectiveForm.Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


