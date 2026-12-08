-- Prove2me | Definitions.hex_93.hex_23.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_RelativeForm_HeightBelow
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_RelativeForm_HeightBelow
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:43.35097+00:00
-- url     : https://prove2.me/theorems/93237973-c9a1-5956-9a3a-beddf077f798
-- title:
--   Height below a bound for a relative form
-- statement:
--   A predicate that the degree of the smooth multipliers of a form, and of the multipliers on every Neron model, is below the real number $H$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:284

import Mathlib
import Definitions.hex_08.hex_ea.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
import Definitions.hex_af.hex_10.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_DegreeBelow
import Definitions.hex_c7.hex_22.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_IsNeron
import Definitions.hex_0d.hex_fe.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_multipliers
import Definitions.hex_dd.hex_5b.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_smoothMultipliers

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open NumberField IsDedekindDomain Module Neron

def HeightBelow (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (H : ℝ) : Prop := DegreeBelow m (smoothMultipliers K (𝓞 K) (m.formIn K A.functionField)) H ∧
  ∀ 𝒩 : SmoothModel A (𝓞 K), 𝒩.IsNeron → DegreeBelow m (𝒩.multipliers (m.formIn K A.functionField)) H


