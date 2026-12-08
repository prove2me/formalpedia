-- Prove2me | Definitions.hex_58.hex_2d.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_MalleUpperWith
-- name    : ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_MalleUpperWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:53.035184+00:00
-- url     : https://prove2.me/theorems/582da216-4720-5df1-b960-1765416217b0
-- title:
--   Malle-type bound, two-parameter constant
-- statement:
--   A variant of the Malle-type upper bound where the constant $C(d,a,g)$ depends on the degree and other parameters.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:114

import Mathlib
import Definitions.hex_b9.hex_ef.Def_ClassGroupsAndFields_CountingFields_AtMost_v2
import Definitions.hex_c0.hex_4d.Def_ClassGroupsAndFields_CountingFields_index

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.Torsion
open NumberField Module CountingFields

def MalleUpperWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))


