-- Prove2me | Definitions.hex_c5.hex_54.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_NearlyLinearWith
-- name    : ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_NearlyLinearWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:29.949476+00:00
-- url     : https://prove2.me/theorems/c5541a7c-97dd-5aac-8aae-05c5aaa9bf04
-- title:
--   Nearly linear count, two-parameter constant
-- statement:
--   A variant of the nearly linear count bound where the constant $C(d,g)$ depends on the degree $d$ and $g$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:111

import Mathlib
import Definitions.hex_b9.hex_ef.Def_ClassGroupsAndFields_CountingFields_AtMost_v2
import Definitions.hex_2d.hex_f8.Def_ClassGroupsAndFields_CountingFields_instNumberFieldSubtypeAlgebraicClosureRatMemIntermediateFieldValFiniteDimensional_classGroupsAndFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
noncomputable section
namespace Arithmetic.Variants.ExplicitInequalities.Torsion
open NumberField Module CountingFields

def NearlyLinearWith (C : ℕ → ℕ → ℕ) : Prop := ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))


