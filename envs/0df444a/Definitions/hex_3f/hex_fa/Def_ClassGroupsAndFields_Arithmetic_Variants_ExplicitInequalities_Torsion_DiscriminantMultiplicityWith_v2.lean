-- Prove2me | Definitions.hex_3f.hex_fa.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_DiscriminantMultiplicityWith_v2
-- name    : ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_DiscriminantMultiplicityWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:29.965255+00:00
-- url     : https://prove2.me/theorems/3ffa61b8-c5ac-59e3-af52-de3bff30cef5
-- title:
--   Discriminant multiplicity, two-parameter constant
-- statement:
--   A variant of the discriminant multiplicity bound where the constant $C(d,g)$ depends on the degree $d$ and $g$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:108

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

def DiscriminantMultiplicityWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d g D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))


