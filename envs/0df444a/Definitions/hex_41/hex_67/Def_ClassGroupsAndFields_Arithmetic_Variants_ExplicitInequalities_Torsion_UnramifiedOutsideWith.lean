-- Prove2me | Definitions.hex_41.hex_67.Def_ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_UnramifiedOutsideWith
-- name    : ClassGroupsAndFields_Arithmetic_Variants_ExplicitInequalities_Torsion_UnramifiedOutsideWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:29.948572+00:00
-- url     : https://prove2.me/theorems/4167970c-8aff-5f68-bdf2-8aaecd28a281
-- title:
--   Unramified-outside count, two-parameter constant
-- statement:
--   A variant of the unramified-outside-$m$ count where the constant $C(d,g)$ may depend on the degree $d$ as well as $g$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:104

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

def UnramifiedOutsideWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))


