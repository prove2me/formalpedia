-- Prove2me | Definitions.hex_1b.hex_35.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_BombieriLangWith
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_BombieriLangWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:51.738536+00:00
-- url     : https://prove2.me/theorems/1b35ca17-35f7-56a6-98f8-d869b13d6cf7
-- title:
--   Bombieri Lang conjecture with explicit bounds
-- statement:
--   An effective version of the Bombieri Lang conjecture where size bounds come from a given function $G$.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:138

import Mathlib
import Definitions.hex_e0.hex_5b.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_instCharZeroSubtypeFracFieldMemIntermediateFieldFunctionField
import Definitions.hex_d4.hex_9c.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_indeterminateValues
import Definitions.hex_e5.hex_7f.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize
import Definitions.hex_23.hex_46.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_QuotOfSize
import Definitions.hex_0f.hex_7c.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_BigDivisorial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
noncomputable section
namespace Arithmetic.VojtaInequality.SchemeSetting
open NumberField Module MvPolynomial

def BombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t (w o)) →
      (∀ i, Common.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w (f i)) → Common.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint x → x b ≠ 0 →
        (Common.Arithmetic.VojtaInequality.EffectiveForm.Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


