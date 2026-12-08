-- Prove2me | Definitions.hex_e0.hex_b3.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_SizedDataExist
-- name    : BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_SizedDataExist
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:16.040666+00:00
-- url     : https://prove2.me/theorems/e0b3676f-70f5-5e54-afab-badc0325d28a
-- title:
--   Existence of sized data
-- statement:
--   States that for every projective variety of general type over a number field there exist a generator $\theta$, a chart, and sized data satisfying the size conditions for all large enough sizes $g$.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:173

import Mathlib
import Definitions.hex_fd.hex_2d.Def_BombieriLangHypersurface_Arithmetic_DivisorialModels_OneHypersurface
import Definitions.hex_43.hex_c9.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsGeneralType

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial Module

def SizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), Common.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType k V.functionField n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.functionField) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := indeterminateValues V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧ (∀ o, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t (w o)) ∧
        (∀ i, Common.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w (f i)) ∧ Common.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial k m t f


